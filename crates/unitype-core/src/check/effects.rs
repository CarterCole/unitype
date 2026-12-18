//! Effects: what a call may do besides answer.
//!
//! A signature that lists its effects promises a call does nothing else. A
//! refinement may promise fewer, never more, and must list them when what it
//! refines does. A body has the effects of everything it calls, so a body
//! whose signature lists its effects may call only signatures whose effects
//! are listed and allowed.

use std::collections::BTreeSet;

use crate::check::error::{CheckErrorKind, Diagnostics, PathSeg, TypePath};
use crate::check::{CheckedWorkspace, SigIx};
use crate::ident::QualifiedName;
use crate::ir::FunctionSig;

impl CheckedWorkspace {
    /// The effects a signature says a call may have, by declaration: `None`
    /// when it does not say.
    pub fn effects_of(&self, sig: &FunctionSig) -> Option<BTreeSet<QualifiedName>> {
        sig.effects
            .as_ref()
            .map(|effects| effects.iter().filter_map(|r| self.ref_target(r)).collect())
    }
}

/// Checks each refinement's effects against what it refines, and each body's
/// calls against its signature's effects.
pub(crate) fn verify(ws: &CheckedWorkspace, diags: &mut Diagnostics) {
    for ix in (0..ws.sigs.len()).map(SigIx) {
        let sig = ws.sig_at(ix);
        let name = ws.sig_name(ix).clone();
        let path = TypePath::root()
            .then(PathSeg::Universe(name.universe.clone()))
            .then(PathSeg::Sig(name.name.clone()));
        let mine = ws.effects_of(sig);

        if let Some(base_name) = &sig.refines {
            let base = ws.resolve_sig(base_name).map(|b| ws.sig_at(b));
            if let Some(allowed) = base.and_then(|b| ws.effects_of(b)) {
                match &mine {
                    None => diags.error(
                        CheckErrorKind::EffectsNotPromised {
                            sig: name.clone(),
                            base: base_name.clone(),
                        },
                        path.clone(),
                    ),
                    Some(mine) => {
                        for effect in mine.difference(&allowed) {
                            diags.error(
                                CheckErrorKind::EffectNotAllowed {
                                    sig: name.clone(),
                                    base: base_name.clone(),
                                    effect: effect.clone(),
                                },
                                path.clone(),
                            );
                        }
                    }
                }
            }
        }

        let (Some(allowed), Some(body)) = (&mine, &sig.body) else {
            continue;
        };
        let callees: BTreeSet<&QualifiedName> = body.called_signatures().into_iter().collect();
        for callee in callees {
            // An unknown callee is reported where bodies are typed.
            let Some(theirs) = ws.sig(callee) else {
                continue;
            };
            let at = path.then(PathSeg::Body);
            match ws.effects_of(theirs) {
                None => diags.error(
                    CheckErrorKind::BodyEffect {
                        sig: name.clone(),
                        callee: callee.clone(),
                        why: "which does not say what effects it has".to_string(),
                    },
                    at,
                ),
                Some(theirs) => {
                    for effect in theirs.difference(allowed) {
                        diags.error(
                            CheckErrorKind::BodyEffect {
                                sig: name.clone(),
                                callee: callee.clone(),
                                why: format!("which has the effect `{effect}`"),
                            },
                            at.clone(),
                        );
                    }
                }
            }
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

    /// A mail universe with two effects, `send` with `base` effects and
    /// `send_quietly` refining it with `refiner` ones. `null` leaves either
    /// unsaid.
    fn refining(base: &str, refiner: &str) -> String {
        format!(
            r#"{{"universes":[{{"name":"mail",
                "types":[{{"k":"struct","name":"Sent","fields":[{{"name":"to","ty":"str"}}]}},
                         {{"k":"struct","name":"Logged","fields":[]}}],
                "functions":[
                {{"name":"send","params":[{{"name":"to","ty":"str"}},{{"name":"body","ty":"str"}}],
                  "ret":"unit","effects":{base}}},
                {{"name":"send_quietly","refines":"mail::send",
                  "params":[{{"name":"to","ty":"str"}},{{"name":"body","ty":"str"}}],
                  "ret":"unit","effects":{refiner}}}]}}]}}"#
        )
    }

    #[test]
    fn an_effect_must_name_a_declaration() {
        let said = errors(&refining(r#"["Sant"]"#, "null"));
        assert!(said.iter().any(|e| e.contains("Sant")), "{said:?}");
    }

    #[test]
    fn a_refinement_may_have_fewer_effects_and_no_more() {
        assert!(errors(&refining(r#"["Sent","Logged"]"#, r#"["Sent"]"#)).is_empty());
        assert!(errors(&refining(r#"["Sent"]"#, "[]")).is_empty());
        let said = errors(&refining(r#"["Sent"]"#, r#"["Sent","Logged"]"#));
        assert!(
            said.iter()
                .any(|e| e.contains("has the effect `mail::Logged`")),
            "{said:?}"
        );
        let said = errors(&refining(r#"["Sent"]"#, "null"));
        assert!(said.iter().any(|e| e.contains("must say too")), "{said:?}");
        assert!(
            errors(&refining("null", r#"["Sent"]"#)).is_empty(),
            "saying which effects is a stronger claim than saying nothing"
        );
    }

    #[test]
    fn effects_are_part_of_what_the_proposition_is_and_are_a_set() {
        let hash = |effects: &str| {
            let ws =
                check_workspace(Workspace::from_json(&refining(effects, effects)).expect("reads"))
                    .expect("checks");
            sig_hash(ws.sig(&"mail::send".parse().unwrap()).expect("present"))
        };
        let unsaid = hash("null");
        let pure = hash("[]");
        assert_ne!(unsaid, pure, "saying there are none is not saying nothing");
        assert_ne!(pure, hash(r#"["Sent"]"#));
        assert_eq!(
            hash(r#"["Sent","Logged"]"#),
            hash(r#"["mail::Logged","Sent","Sent"]"#),
            "order, repeats and spelling out the home universe change nothing"
        );
    }

    fn calling(outer: &str, inner: &str) -> String {
        format!(
            r#"{{"universes":[{{"name":"mail",
                "types":[{{"k":"struct","name":"Sent","fields":[]}},
                         {{"k":"struct","name":"Logged","fields":[]}}],
                "functions":[
                {{"name":"send","params":[{{"name":"to","ty":"str"}}],"ret":"unit","effects":{inner}}},
                {{"name":"welcome","params":[{{"name":"to","ty":"str"}}],"ret":"unit","effects":{outer},
                  "body":{{"k":"call","sig":"mail::send","args":[{{"k":"var","name":"to"}}]}}}}]}}]}}"#
        )
    }

    #[test]
    fn a_body_has_the_effects_of_what_it_calls() {
        assert!(errors(&calling(r#"["Sent"]"#, r#"["Sent"]"#)).is_empty());
        let said = errors(&calling("[]", r#"["Sent"]"#));
        assert!(
            said.iter()
                .any(|e| e.contains("has the effect `mail::Sent`")),
            "{said:?}"
        );
        let said = errors(&calling(r#"["Sent"]"#, "null"));
        assert!(
            said.iter()
                .any(|e| e.contains("does not say what effects it has")),
            "{said:?}"
        );
        assert!(
            errors(&calling("null", "null")).is_empty(),
            "a body whose signature says nothing is held to nothing"
        );
    }
}
