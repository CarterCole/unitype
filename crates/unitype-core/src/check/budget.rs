//! Budgets: the most a call may use of each resource, in units rather than
//! complexity classes.
//!
//! A refinement follows the budget of what it refines the way it follows its
//! complexity bounds: each ceiling at or below the one it refines, a ceiling on
//! every axis that one bounds, and money in the same currency.
//!
//! A body is held to its signature's budget by working out the most it could
//! use. A call costs what the called signature's budget allows, since that is
//! all anyone knows about whichever proof answers it. Calls made one after
//! another add up on the axes that add up and take the largest on the ones that
//! are peaks; of two arms only one runs, so the larger counts. A call made once
//! for each item of a list has no bound on any axis that adds up, because a
//! list has no bound on its length here.

use crate::check::error::{CheckErrorKind, Diagnostics, PathSeg, TypePath};
use crate::check::{CheckedWorkspace, SigIx};
use crate::ident::QualifiedName;
use crate::ir::{Expr, Functor};
use crate::resource::{Axis, Budget, Currency, Decimal, Money, Payment};

/// Checks every refinement's budget against what it refines, and every body
/// against its own signature's budget.
pub(crate) fn verify(ws: &CheckedWorkspace, diags: &mut Diagnostics) {
    for ix in (0..ws.sigs.len()).map(SigIx) {
        let sig = ws.sig_at(ix);
        let name = ws.sig_name(ix).clone();
        let path = TypePath::root()
            .then(PathSeg::Universe(name.universe.clone()))
            .then(PathSeg::Sig(name.name.clone()));

        if let Some(base_name) = &sig.refines {
            if let Some(base_ix) = ws.resolve_sig(base_name) {
                refinement(
                    &name,
                    &sig.budget,
                    base_name,
                    &ws.sig_at(base_ix).budget,
                    &path.then(PathSeg::Budget),
                    diags,
                );
            }
        }

        if let Some(body) = &sig.body {
            if !sig.budget.is_empty() {
                let most = worst(ws, body);
                within(&name, &sig.budget, &most, &path.then(PathSeg::Body), diags);
            }
        }
    }
}

fn refinement(
    sig: &QualifiedName,
    have: &Budget,
    base: &QualifiedName,
    want: &Budget,
    path: &TypePath,
    diags: &mut Diagnostics,
) {
    for axis in Axis::ALL {
        let Some(bound) = want.ceiling(axis) else {
            continue;
        };
        match have.ceiling(axis) {
            None => diags.error(
                CheckErrorKind::CostNotPromised {
                    sig: sig.clone(),
                    base: base.clone(),
                    axis: axis.token(),
                    bound: bound.to_string(),
                },
                path.clone(),
            ),
            Some(mine) if mine > bound => diags.error(
                CheckErrorKind::CostTooHigh {
                    sig: sig.clone(),
                    base: base.clone(),
                    axis: axis.token(),
                    have: mine.to_string(),
                    bound: bound.to_string(),
                },
                path.clone(),
            ),
            Some(_) => {}
        }
    }

    for payment in Payment::ALL {
        let Some(bound) = want.money_ceiling(payment) else {
            continue;
        };
        match have.money_ceiling(payment) {
            None => diags.error(
                CheckErrorKind::CostNotPromised {
                    sig: sig.clone(),
                    base: base.clone(),
                    axis: payment.token(),
                    bound: bound.money().to_string(),
                },
                path.clone(),
            ),
            Some(mine) if mine.currency != bound.currency => diags.error(
                CheckErrorKind::CurrencyMismatch {
                    sig: sig.clone(),
                    other: base.clone(),
                    have: mine.currency.to_string(),
                    want: bound.currency.to_string(),
                },
                path.clone(),
            ),
            Some(mine) if mine.max > bound.max => diags.error(
                CheckErrorKind::CostTooHigh {
                    sig: sig.clone(),
                    base: base.clone(),
                    axis: payment.token(),
                    have: mine.money().to_string(),
                    bound: bound.money().to_string(),
                },
                path.clone(),
            ),
            Some(_) => {}
        }
    }
}

/// The most of one resource a body could use, or why there is no most.
type Most<T> = Result<T, String>;

/// The most a body could use of every resource.
#[derive(Clone, Debug)]
struct Worst {
    axes: [Most<u64>; Axis::COUNT],
    /// Each kind of money, by [`Payment::index`]. `None` is no money at all,
    /// which needs no currency.
    money: [Most<Option<Money>>; 2],
}

const UNBOUNDED_LIST: &str =
    "repeats a call once for each item of a list, and nothing bounds how many items there are";

impl Worst {
    fn nothing() -> Self {
        Worst {
            axes: std::array::from_fn(|_| Ok(0)),
            money: [Ok(None), Ok(None)],
        }
    }

    fn axis(&self, axis: Axis) -> &Most<u64> {
        &self.axes[axis.index()]
    }

    /// One call: what its signature's budget allows.
    fn call(callee: &QualifiedName, budget: &Budget) -> Self {
        let axes = Axis::ALL.map(|axis| {
            budget
                .ceiling(axis)
                .ok_or_else(|| format!("calls `{callee}`, which does not bound its {axis}"))
        });
        let money = Payment::ALL.map(|payment| {
            budget
                .money_ceiling(payment)
                .map(|m| Some(m.money()))
                .ok_or_else(|| format!("calls `{callee}`, which does not bound its {payment}"))
        });
        Worst { axes, money }
    }

    /// This, then that.
    fn then(self, next: Worst) -> Self {
        let mut axes = self.axes;
        for axis in Axis::ALL {
            let i = axis.index();
            let a = std::mem::replace(&mut axes[i], Ok(0));
            axes[i] = match (a, &next.axes[i]) {
                (Err(why), _) => Err(why),
                (_, Err(why)) => Err(why.clone()),
                (Ok(a), Ok(b)) if axis.adds_up() => a
                    .checked_add(*b)
                    .ok_or_else(|| format!("may use more {axis} than can be counted")),
                (Ok(a), Ok(b)) => Ok(a.max(*b)),
            };
        }
        let [a0, a1] = self.money;
        let [b0, b1] = next.money;
        let money = [
            combine_money(a0, b0, |a, b| a.checked_add(b)),
            combine_money(a1, b1, |a, b| a.checked_add(b)),
        ];
        Worst { axes, money }
    }

    /// This or that, whichever turns out to run.
    fn or(self, other: Worst) -> Self {
        let mut axes = self.axes;
        for i in 0..axes.len() {
            let a = std::mem::replace(&mut axes[i], Ok(0));
            axes[i] = match (a, &other.axes[i]) {
                (Err(why), _) => Err(why),
                (_, Err(why)) => Err(why.clone()),
                (Ok(a), Ok(b)) => Ok(a.max(*b)),
            };
        }
        let [a0, a1] = self.money;
        let [b0, b1] = other.money;
        let money = [
            combine_money(a0, b0, |a, b| Some(a.max(b))),
            combine_money(a1, b1, |a, b| Some(a.max(b))),
        ];
        Worst { axes, money }
    }

    /// This, done once for each item of a list.
    fn for_each_item(self) -> Self {
        let mut axes = self.axes;
        for axis in Axis::ALL {
            let i = axis.index();
            if axis.adds_up() && axes[i] != Ok(0) {
                let why = match &axes[i] {
                    Err(why) => why.clone(),
                    Ok(_) => UNBOUNDED_LIST.to_string(),
                };
                axes[i] = Err(why);
            }
        }
        let money = self.money.map(|m| match m {
            Ok(Some(m)) if !m.amount.is_zero() => Err(UNBOUNDED_LIST.to_string()),
            other => other,
        });
        Worst { axes, money }
    }
}

fn combine_money(
    a: Most<Option<Money>>,
    b: Most<Option<Money>>,
    join: impl Fn(Decimal, Decimal) -> Option<Decimal>,
) -> Most<Option<Money>> {
    match (a?, b?) {
        (None, other) | (other, None) => Ok(other),
        (Some(a), Some(b)) => {
            if a.currency != b.currency {
                return Err(currency_clash(&a.currency, &b.currency));
            }
            let amount = join(a.amount, b.amount)
                .ok_or_else(|| "may cost more than can be counted".to_string())?;
            Ok(Some(Money {
                amount,
                currency: a.currency,
            }))
        }
    }
}

fn currency_clash(a: &Currency, b: &Currency) -> String {
    format!(
        "calls things priced in both {a} and {b}, which cannot be added without an exchange rate"
    )
}

/// The most an expression could use.
fn worst(ws: &CheckedWorkspace, e: &Expr) -> Worst {
    match e {
        Expr::Call { sig, args } => {
            let callee = match ws.sig(sig) {
                Some(callee) => Worst::call(sig, &callee.budget),
                // An unknown callee is reported where bodies are typed.
                None => Worst::nothing(),
            };
            in_turn(ws, args.iter()).then(callee)
        }
        Expr::If {
            cond,
            then,
            otherwise,
        } => worst(ws, cond).then(worst(ws, then).or(worst(ws, otherwise))),
        Expr::Case {
            value, some, none, ..
        } => worst(ws, value).then(worst(ws, some).or(worst(ws, none))),
        Expr::Match { value, arms, .. } => {
            let arms = arms
                .iter()
                .map(|arm| worst(ws, &arm.body))
                .reduce(Worst::or)
                .unwrap_or_else(Worst::nothing);
            worst(ws, value).then(arms)
        }
        Expr::MapThrough {
            functor,
            value,
            body,
            ..
        } => {
            let each = worst(ws, body);
            let each = match functor {
                Functor::List => each.for_each_item(),
                // At most once.
                Functor::Optional | Functor::Future => each,
            };
            worst(ws, value).then(each)
        }
        Expr::Fold {
            list, init, body, ..
        } => worst(ws, list)
            .then(worst(ws, init))
            .then(worst(ws, body).for_each_item()),
        other => in_turn(ws, other.children().into_iter()),
    }
}

/// The most expressions evaluated one after another could use.
fn in_turn<'a>(ws: &CheckedWorkspace, items: impl Iterator<Item = &'a Expr>) -> Worst {
    items.fold(Worst::nothing(), |acc, e| acc.then(worst(ws, e)))
}

/// Reports each axis on which the most a body could use is over its budget.
fn within(
    sig: &QualifiedName,
    budget: &Budget,
    most: &Worst,
    path: &TypePath,
    diags: &mut Diagnostics,
) {
    let over = |axis: &'static str, bound: String, why: String, diags: &mut Diagnostics| {
        diags.error(
            CheckErrorKind::BodyOverBudget {
                sig: sig.clone(),
                axis,
                bound,
                why,
            },
            path.clone(),
        );
    };

    for axis in Axis::ALL {
        let Some(bound) = budget.ceiling(axis) else {
            continue;
        };
        match most.axis(axis) {
            Err(why) => over(axis.token(), bound.to_string(), why.clone(), diags),
            Ok(used) if *used > bound => over(
                axis.token(),
                bound.to_string(),
                format!("may use {used}"),
                diags,
            ),
            Ok(_) => {}
        }
    }

    for payment in Payment::ALL {
        let Some(bound) = budget.money_ceiling(payment) else {
            continue;
        };
        let name = payment.token();
        match &most.money[payment.index()] {
            Err(why) => over(name, bound.money().to_string(), why.clone(), diags),
            Ok(None) => {}
            Ok(Some(used)) if used.currency != bound.currency => over(
                name,
                bound.money().to_string(),
                currency_clash(&used.currency, &bound.currency),
                diags,
            ),
            Ok(Some(used)) if used.amount > bound.max => over(
                name,
                bound.money().to_string(),
                format!("may cost {used}"),
                diags,
            ),
            Ok(Some(_)) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::Workspace;
    use crate::canon::sig_hash;
    use crate::check::check_workspace;

    fn errors(json: &str) -> Vec<String> {
        check_workspace(Workspace::from_json(json).expect("reads"))
            .err()
            .map(|d| d.errors.iter().map(ToString::to_string).collect())
            .unwrap_or_default()
    }

    /// `send` with `base` as its budget, and `send_fast` refining it with
    /// `refiner`.
    fn refining(base: &str, refiner: &str) -> String {
        format!(
            r#"{{"universes":[{{"name":"mail","functions":[
                {{"name":"send","params":[{{"name":"to","ty":"str"}}],"ret":"unit","budget":{base}}},
                {{"name":"send_fast","refines":"mail::send",
                  "params":[{{"name":"to","ty":"str"}}],"ret":"unit","budget":{refiner}}}]}}]}}"#
        )
    }

    #[test]
    fn a_refinement_may_lower_a_ceiling_and_never_raise_one() {
        let cheap = r#"{"money":{"max":"0.0001","currency":"USD"},"cpu_ms":{"max":50}}"#;
        let cheaper = r#"{"money":{"max":"0.00005","currency":"USD"},"cpu_ms":{"max":20}}"#;
        assert!(errors(&refining(cheap, cheaper)).is_empty());

        let said = errors(&refining(cheaper, cheap));
        assert_eq!(said.len(), 2, "{said:?}");
        assert!(said.iter().all(|e| e.contains("is more than")), "{said:?}");
    }

    #[test]
    fn a_refinement_must_bound_what_it_refines_bounds_in_the_same_currency() {
        let said = errors(&refining(
            r#"{"money":{"max":"1","currency":"USD"}}"#,
            r#"{"cpu_ms":{"max":20}}"#,
        ));
        assert!(
            said.iter().any(|e| e.contains("must bound it too")),
            "{said:?}"
        );

        let said = errors(&refining(
            r#"{"money":{"max":"1","currency":"USD"}}"#,
            r#"{"money":{"max":"0.5","currency":"EUR"}}"#,
        ));
        assert!(
            said.iter().any(|e| e.contains("counts it in USD")),
            "{said:?}"
        );
    }

    #[test]
    fn a_budget_is_part_of_what_the_proposition_is() {
        let hash = |budget: &str| {
            let json = format!(
                r#"{{"universes":[{{"name":"mail","functions":[
                    {{"name":"send","params":[{{"name":"to","ty":"str"}}],"ret":"unit"{budget}}}]}}]}}"#
            );
            let ws = check_workspace(Workspace::from_json(&json).expect("reads")).expect("checks");
            sig_hash(ws.sig(&"mail::send".parse().unwrap()).expect("present"))
        };
        let bare = hash("");
        assert_eq!(
            bare,
            hash(r#","budget":{}"#),
            "an empty budget says nothing"
        );
        let a = hash(r#","budget":{"money":{"max":"0.00005","currency":"USD"}}"#);
        let b = hash(r#","budget":{"money":{"max":"0.000050","currency":"USD"}}"#);
        assert_ne!(bare, a, "a different budget is a different proposition");
        assert_eq!(a, b, "one amount, however it is written, is one address");
    }

    /// A body that sends twice, or once in each arm, or once per item.
    fn body(budget: &str, body: &str) -> String {
        format!(
            r#"{{"universes":[{{"name":"mail","functions":[
                {{"name":"send","params":[{{"name":"to","ty":"str"}}],"ret":"unit",
                  "budget":{{"money":{{"max":"0.00005","currency":"USD"}},"cpu_ms":{{"max":20}},
                             "memory_bytes":{{"max":1000}}}}}},
                {{"name":"notify","params":[{{"name":"a","ty":"str"}},{{"name":"b","ty":"str"}},
                                             {{"name":"many","ty":"[str]"}}],
                  "ret":"unit","budget":{budget},"body":{body}}}]}}]}}"#
        )
    }

    const SEND_A: &str = r#"{"k":"call","sig":"mail::send","args":[{"k":"var","name":"a"}]}"#;
    const SEND_B: &str = r#"{"k":"call","sig":"mail::send","args":[{"k":"var","name":"b"}]}"#;

    fn twice() -> String {
        format!(r#"{{"k":"let","name":"x","value":{SEND_A},"body":{SEND_B}}}"#)
    }

    #[test]
    fn calls_one_after_another_add_up_and_memory_does_not() {
        let fits = r#"{"money":{"max":"0.0001","currency":"USD"},"cpu_ms":{"max":40},"memory_bytes":{"max":1000}}"#;
        assert!(
            errors(&body(fits, &twice())).is_empty(),
            "{:?}",
            errors(&body(fits, &twice()))
        );

        let tight = r#"{"money":{"max":"0.00009","currency":"USD"},"cpu_ms":{"max":39}}"#;
        let said = errors(&body(tight, &twice()));
        assert!(
            said.iter().any(|e| e.contains("may cost 0.0001 USD")),
            "{said:?}"
        );
        assert!(said.iter().any(|e| e.contains("may use 40")), "{said:?}");
    }

    #[test]
    fn of_two_arms_only_one_runs() {
        let one_arm = format!(
            r#"{{"k":"if","cond":{{"k":"lit","value":true}},"then":{SEND_A},"else":{SEND_B}}}"#
        );
        let once = r#"{"money":{"max":"0.00005","currency":"USD"},"cpu_ms":{"max":20}}"#;
        assert!(errors(&body(once, &one_arm)).is_empty());
    }

    #[test]
    fn a_call_for_each_item_has_no_bound_except_on_a_peak() {
        // Sent to each, then nothing: the body produces what `notify` returns.
        let each = r#"{"k":"let","name":"sent","value":
                         {"k":"map_through","functor":"list","value":{"k":"var","name":"many"},"var":"to",
                          "body":{"k":"call","sig":"mail::send","args":[{"k":"var","name":"to"}]}},
                       "body":{"k":"lit","value":null}}"#;
        let said = errors(&body(r#"{"money":{"max":"1","currency":"USD"}}"#, each));
        assert!(
            said.iter().any(|e| e.contains("once for each item")),
            "{said:?}"
        );
        let peak = errors(&body(r#"{"memory_bytes":{"max":1000}}"#, each));
        assert!(
            peak.is_empty(),
            "a peak is the same however many times it is reached: {peak:?}"
        );
    }

    #[test]
    fn a_body_that_calls_something_unbounded_is_unbounded() {
        let said = errors(&body(r#"{"gpu_ms":{"max":1}}"#, &twice()));
        assert!(
            said.iter().any(|e| e.contains("does not bound its gpu_ms")),
            "{said:?}"
        );
    }

    #[test]
    fn a_refinement_may_not_commit_to_more_a_month() {
        let said = errors(&refining(
            r#"{"money_monthly":{"max":"0.05","currency":"USD"}}"#,
            r#"{"money_monthly":{"max":"0.1","currency":"USD"}}"#,
        ));
        assert!(
            said.iter()
                .any(|e| e.contains("money_monthly 0.1 USD is more than")),
            "{said:?}"
        );
        let said = errors(&refining(
            r#"{"money_monthly":{"max":"0.05","currency":"USD"}}"#,
            "{}",
        ));
        assert!(
            said.iter().any(|e| e.contains("must bound it too")),
            "{said:?}"
        );
    }

    /// `summarize` asks a model twice; each answer is at most 4096 tokens.
    fn asking_twice(budget: &str) -> String {
        format!(
            r#"{{"universes":[{{"name":"llm","functions":[
                {{"name":"complete","params":[{{"name":"prompt","ty":"str"}}],"ret":"str",
                  "budget":{{"input_tokens":{{"max":200000}},"output_tokens":{{"max":4096}},
                             "money":{{"max":"0.7","currency":"USD"}}}}}},
                {{"name":"summarize","params":[{{"name":"text","ty":"str"}}],"ret":"str",
                  "budget":{budget},
                  "body":{{"k":"let","name":"draft",
                    "value":{{"k":"call","sig":"llm::complete","args":[{{"k":"var","name":"text"}}]}},
                    "body":{{"k":"call","sig":"llm::complete","args":[{{"k":"var","name":"draft"}}]}}}}}}]}}]}}"#
        )
    }

    #[test]
    fn tokens_add_up_across_the_calls_a_body_makes() {
        let fits = r#"{"output_tokens":{"max":8192},"money":{"max":"1.4","currency":"USD"}}"#;
        assert!(
            errors(&asking_twice(fits)).is_empty(),
            "{:?}",
            errors(&asking_twice(fits))
        );
        let said = errors(&asking_twice(
            r#"{"output_tokens":{"max":8000},"money":{"max":"1","currency":"USD"}}"#,
        ));
        assert!(said.iter().any(|e| e.contains("may use 8192")), "{said:?}");
        assert!(
            said.iter().any(|e| e.contains("may cost 1.4 USD")),
            "{said:?}"
        );
        let said = errors(&asking_twice(
            r#"{"money_monthly":{"max":"0","currency":"USD"}}"#,
        ));
        assert!(
            said.iter()
                .any(|e| e.contains("does not bound its money_monthly")),
            "{said:?}"
        );
    }
}
