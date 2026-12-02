//! Plan graphs: which plan feeds which, and whether the windows fit.
//!
//! A plan is a signature. Its parameters are the futures it consumes, each with
//! the window its input must arrive in, and its return is the future it commits
//! to. A plan graph names its plans, tasks and actors, and wraps a [`Graph`] that
//! relates them: `feeds` from plan to plan, `realizes` from task to plan, and
//! `performs` from actor to task. The graph is rooted to its result.
//!
//! [`check`] runs the rules in order, and reports the first stage that fails,
//! because each stage assumes the ones before it hold:
//!
//! 1. The graph's own rules, from [`Graph::check`].
//! 2. Well-formedness: the three kinds of node are exactly the graph's nodes;
//!    each feed fills a parameter, and each parameter is filled exactly once;
//!    each task realizes one plan and has one performer; each plan is realized
//!    by at most one task; and every window has a max.
//! 3. Acyclicity over `feeds`.
//! 4. Windows: each feed fits the input it fills, and each plan with inputs
//!    promises no sooner than its last input is due.
//!
//! Tasks' existences and deliveries, and replanning after a miss, happen at run
//! time, and are not checked here.

use std::collections::{HashMap, HashSet};

use crate::check::CheckedWorkspace;
use crate::graph::{self, Graph, GraphError, Reach};
use crate::ident::QualifiedName;
use crate::ir::{Bounds, FunctionSig, Type};
use crate::value::Value;

/// The three kinds of node in a plan graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Plan,
    Task,
    Actor,
}

impl Kind {
    fn noun(self) -> &'static str {
        match self {
            Kind::Plan => "plan",
            Kind::Task => "task",
            Kind::Actor => "actor",
        }
    }
}

/// A plan graph, read out of a value of type `plan::PlanGraph`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanGraph {
    /// The universe whose signatures are the plans.
    pub universe: String,
    /// The plans, by name in that universe.
    pub plans: Vec<String>,
    /// The tasks that carry plans out.
    pub tasks: Vec<String>,
    /// The actors that perform tasks.
    pub actors: Vec<String>,
    /// The nodes and relationships of the graph.
    pub graph: Graph,
}

/// What is wrong with a plan graph.
#[derive(thiserror::Error, Debug, Clone, PartialEq, Eq)]
pub enum PlanError {
    /// The value is not a plan graph at all.
    #[error("{0}")]
    Malformed(String),
    /// The graph breaks one of its own rules.
    #[error("{0}")]
    Graph(GraphError),
    /// A plan graph is a directed graph rooted to its result.
    #[error(
        "a plan graph is a directed graph rooted to its result, so it needs `directed: true`, a `root`, and `root_reach: to`"
    )]
    NotRootedToResult,
    /// The root is not a plan, so the result is not a plan's.
    #[error("the root `{0}` is not a plan")]
    RootNotPlan(String),
    /// A plan names no signature in the universe.
    #[error("`{0}` is not a signature in its universe")]
    UnknownPlan(String),
    /// A plan, task or actor is listed twice.
    #[error("`{0}` is listed more than once")]
    DuplicateName(String),
    /// One name is listed as two kinds of node.
    #[error("`{0}` is listed as both a {1} and a {2}")]
    Overlap(String, &'static str, &'static str),
    /// A plan, task or actor is listed but is not a node of the graph.
    #[error("`{0}` is listed as a {1}, but is not a node of the graph")]
    MissingNode(String, &'static str),
    /// A node of the graph is not listed as a plan, task or actor.
    #[error("node `{0}` is not listed as a plan, a task or an actor")]
    UnlistedNode(String),
    /// A relationship joins the wrong kinds of node.
    #[error("`{rel}` must join {expect}, but {edge} does not")]
    BadEdge {
        /// The relationship.
        rel: String,
        /// What it must join, in words.
        expect: &'static str,
        /// The edge, as written.
        edge: String,
    },
    /// A relationship the plan layer does not use.
    #[error("`{rel}` is not a relationship of a plan graph, so {edge} is refused")]
    UnknownRelation {
        /// The relationship.
        rel: String,
        /// The edge, as written.
        edge: String,
    },
    /// A feed does not say which parameter it fills.
    #[error("the feed {0} names no parameter")]
    MissingLabel(String),
    /// A feed names a parameter the consumer does not have.
    #[error("`{label}` is not a parameter of {plan}")]
    NoSuchParam {
        /// The consuming plan.
        plan: String,
        /// The parameter the feed names.
        label: String,
    },
    /// A parameter is fed by more than one feed.
    #[error("parameter `{label}` of {plan} is fed more than once")]
    FedTwice {
        /// The consuming plan.
        plan: String,
        /// The parameter.
        label: String,
    },
    /// A parameter is fed by nothing.
    #[error("parameter `{label}` of {plan} is fed by nothing")]
    Unfed {
        /// The consuming plan.
        plan: String,
        /// The parameter.
        label: String,
    },
    /// A task does not realize exactly one plan.
    #[error("task `{task}` realizes {count} plans, but must realize exactly one")]
    TaskRealizes {
        /// The task.
        task: String,
        /// How many plans it realizes.
        count: usize,
    },
    /// A plan is realized by more than one task.
    #[error("{plan} is realized by {count} tasks, but at most one may realize it")]
    PlanRealized {
        /// The plan.
        plan: String,
        /// How many tasks realize it.
        count: usize,
    },
    /// A task does not have exactly one performer.
    #[error("task `{task}` has {count} performers, but must have exactly one")]
    Performers {
        /// The task.
        task: String,
        /// How many actors perform it.
        count: usize,
    },
    /// A commitment or an input is not a future.
    #[error("{at} is `{ty}`, which is not a future")]
    NotAFuture {
        /// Where the type is.
        at: String,
        /// The type, as written.
        ty: String,
    },
    /// A future has no window, so nothing says when it must arrive.
    #[error("{at} is `{ty}`, which has no window")]
    NoWindow {
        /// Where the future is.
        at: String,
        /// The type, as written.
        ty: String,
    },
    /// A future's window has no max, so nothing bounds when it arrives.
    #[error("{at} is `{ty}`, whose window has no max")]
    OpenWindow {
        /// Where the future is.
        at: String,
        /// The type, as written.
        ty: String,
    },
    /// The feeds loop back on themselves.
    #[error("cycle: {}", .0.join(" → "))]
    Cycle(Vec<String>),
    /// A feed's producer does not fit the input it fills.
    #[error("feed {feed}: {from} is not usable where {to} is expected")]
    Fit {
        /// The feed, as producer, consumer and parameter.
        feed: String,
        /// The producer's commitment.
        from: String,
        /// The input's window.
        to: String,
    },
    /// A plan promises a result before one of its inputs is due.
    #[error("{plan} promises {commits}, but its input `{input}` is due by {due}")]
    ShortStep {
        /// The plan.
        plan: String,
        /// Its commitment.
        commits: Bounds,
        /// The input that is due last.
        input: String,
        /// When that input is due.
        due: Bounds,
    },
}

/// What the wiring stage learned about a plan graph: each plan's signature, and
/// each feed as a producer, a consumer and the parameter it fills.
struct Wiring<'w> {
    sigs: HashMap<String, &'w FunctionSig>,
    feeds: Vec<Feed>,
}

struct Feed {
    producer: String,
    consumer: String,
    label: String,
}

impl PlanGraph {
    /// Reads a plan graph out of a value of type `plan::PlanGraph`.
    pub fn from_value(value: &Value) -> Result<PlanGraph, PlanError> {
        let malformed = |e: String| PlanError::Malformed(e);
        let graph_value = graph::field(value, "graph").map_err(malformed)?;
        Ok(PlanGraph {
            universe: graph::text(value, "universe").map_err(malformed)?,
            plans: graph::texts(value, "plans").map_err(malformed)?,
            tasks: graph::texts(value, "tasks").map_err(malformed)?,
            actors: graph::keys(value, "actors").map_err(malformed)?,
            graph: Graph::from_value(graph_value)
                .map_err(|e| PlanError::Malformed(e.to_string()))?,
        })
    }

    /// Checks the graph's stages against the signatures in `ws`, stopping at the
    /// first stage that fails.
    pub fn check(&self, ws: &CheckedWorkspace) -> Result<(), Vec<PlanError>> {
        self.graph
            .check()
            .map_err(|errors| errors.into_iter().map(PlanError::Graph).collect::<Vec<_>>())?;
        let wiring = self.wiring(ws)?;
        self.acyclic(&wiring)?;
        self.windows(ws, &wiring)
    }

    /// `universe::name`, for a plan.
    fn qualified(&self, plan: &str) -> String {
        format!("{}::{plan}", self.universe)
    }

    /// The signature a plan names, if the universe declares one.
    fn signature<'w>(&self, ws: &'w CheckedWorkspace, plan: &str) -> Option<&'w FunctionSig> {
        let name: QualifiedName = format!("{}::{plan}", self.universe).parse().ok()?;
        ws.sig(&name)
    }

    /// Every plan, task and actor, in the order they are listed.
    fn listed(&self) -> Vec<(&str, Kind)> {
        self.plans
            .iter()
            .map(|p| (p.as_str(), Kind::Plan))
            .chain(self.tasks.iter().map(|t| (t.as_str(), Kind::Task)))
            .chain(self.actors.iter().map(|a| (a.as_str(), Kind::Actor)))
            .collect()
    }

    /// Stage two: the shape of the wiring, and every window having a max.
    fn wiring<'w>(&self, ws: &'w CheckedWorkspace) -> Result<Wiring<'w>, Vec<PlanError>> {
        let mut errors = Vec::new();

        if !(self.graph.directed
            && self.graph.root.is_some()
            && self.graph.root_reach == Some(Reach::To))
        {
            errors.push(PlanError::NotRootedToResult);
        }
        if let Some(root) = &self.graph.root {
            if !self.plans.contains(root) {
                errors.push(PlanError::RootNotPlan(root.clone()));
            }
        }

        let mut kinds: HashMap<&str, Kind> = HashMap::new();
        for (name, kind) in self.listed() {
            match kinds.insert(name, kind) {
                None => {}
                Some(earlier) if earlier == kind => {
                    errors.push(PlanError::DuplicateName(name.to_string()))
                }
                Some(earlier) => errors.push(PlanError::Overlap(
                    name.to_string(),
                    earlier.noun(),
                    kind.noun(),
                )),
            }
        }

        let nodes: HashSet<&str> = self.graph.nodes.iter().map(String::as_str).collect();
        for (name, kind) in self.listed() {
            if !nodes.contains(name) {
                errors.push(PlanError::MissingNode(name.to_string(), kind.noun()));
            }
        }
        for node in &self.graph.nodes {
            if !kinds.contains_key(node.as_str()) {
                errors.push(PlanError::UnlistedNode(node.clone()));
            }
        }

        let mut sigs: HashMap<String, &'w FunctionSig> = HashMap::new();
        for plan in &self.plans {
            let Some(sig) = self.signature(ws, plan) else {
                errors.push(PlanError::UnknownPlan(self.qualified(plan)));
                continue;
            };
            sigs.insert(plan.clone(), sig);
            let at = self.qualified(plan);
            window_of(&sig.ret, &format!("the commitment of {at}"), &mut errors);
            for param in &sig.params {
                window_of(
                    &param.ty,
                    &format!("the input `{}` of {at}", param.name),
                    &mut errors,
                );
            }
        }

        let mut feeds = Vec::new();
        let mut fed: HashSet<(String, String)> = HashSet::new();
        let mut realizes_out: HashMap<&str, usize> = HashMap::new();
        let mut realized_by: HashMap<&str, usize> = HashMap::new();
        let mut performed_by: HashMap<&str, usize> = HashMap::new();
        for edge in &self.graph.edges {
            // An endpoint that is not listed was reported above.
            let (Some(&from), Some(&to)) =
                (kinds.get(edge.from.as_str()), kinds.get(edge.to.as_str()))
            else {
                continue;
            };
            let described = || graph::describe_edge(edge, self.graph.directed);
            let bad = |rel: &str, expect: &'static str| PlanError::BadEdge {
                rel: rel.to_string(),
                expect,
                edge: described(),
            };

            match edge.rel.as_str() {
                "feeds" => {
                    if (from, to) != (Kind::Plan, Kind::Plan) {
                        errors.push(bad("feeds", "a plan to a plan"));
                        continue;
                    }
                    let Some(label) = &edge.label else {
                        errors.push(PlanError::MissingLabel(described()));
                        continue;
                    };
                    let Some(sig) = sigs.get(edge.to.as_str()) else {
                        continue;
                    };
                    if !sig.params.iter().any(|p| p.name.as_str() == label) {
                        errors.push(PlanError::NoSuchParam {
                            plan: self.qualified(&edge.to),
                            label: label.clone(),
                        });
                        continue;
                    }
                    if !fed.insert((edge.to.clone(), label.clone())) {
                        errors.push(PlanError::FedTwice {
                            plan: self.qualified(&edge.to),
                            label: label.clone(),
                        });
                    }
                    feeds.push(Feed {
                        producer: edge.from.clone(),
                        consumer: edge.to.clone(),
                        label: label.clone(),
                    });
                }
                "realizes" => {
                    if (from, to) != (Kind::Task, Kind::Plan) {
                        errors.push(bad("realizes", "a task to a plan"));
                        continue;
                    }
                    *realizes_out.entry(edge.from.as_str()).or_insert(0) += 1;
                    *realized_by.entry(edge.to.as_str()).or_insert(0) += 1;
                }
                "performs" => {
                    if (from, to) != (Kind::Actor, Kind::Task) {
                        errors.push(bad("performs", "an actor to a task"));
                        continue;
                    }
                    *performed_by.entry(edge.to.as_str()).or_insert(0) += 1;
                }
                other => errors.push(PlanError::UnknownRelation {
                    rel: other.to_string(),
                    edge: described(),
                }),
            }
        }

        for task in &self.tasks {
            let realizes = realizes_out.get(task.as_str()).copied().unwrap_or(0);
            if realizes != 1 {
                errors.push(PlanError::TaskRealizes {
                    task: task.clone(),
                    count: realizes,
                });
            }
            let performers = performed_by.get(task.as_str()).copied().unwrap_or(0);
            if performers != 1 {
                errors.push(PlanError::Performers {
                    task: task.clone(),
                    count: performers,
                });
            }
        }
        for plan in &self.plans {
            let count = realized_by.get(plan.as_str()).copied().unwrap_or(0);
            if count > 1 {
                errors.push(PlanError::PlanRealized {
                    plan: self.qualified(plan),
                    count,
                });
            }
        }

        for plan in &self.plans {
            let Some(sig) = sigs.get(plan.as_str()) else {
                continue;
            };
            for param in &sig.params {
                if !fed.contains(&(plan.clone(), param.name.to_string())) {
                    errors.push(PlanError::Unfed {
                        plan: self.qualified(plan),
                        label: param.name.to_string(),
                    });
                }
            }
        }

        if errors.is_empty() {
            Ok(Wiring { sigs, feeds })
        } else {
            Err(errors)
        }
    }

    /// Stage three: no feed leads back to where it started.
    fn acyclic(&self, wiring: &Wiring<'_>) -> Result<(), Vec<PlanError>> {
        let plans: Vec<&str> = self.plans.iter().map(String::as_str).collect();
        let feeds: Vec<(&str, &str)> = wiring
            .feeds
            .iter()
            .map(|f| (f.producer.as_str(), f.consumer.as_str()))
            .collect();
        match graph::find_cycle(&plans, &feeds) {
            None => Ok(()),
            Some(cycle) => Err(vec![PlanError::Cycle(
                cycle.iter().map(|p| self.qualified(p)).collect(),
            )]),
        }
    }

    /// Stage four: each feed fits the input it fills, and each plan with inputs
    /// commits to a max no earlier than the last of them.
    fn windows(&self, ws: &CheckedWorkspace, wiring: &Wiring<'_>) -> Result<(), Vec<PlanError>> {
        let mut errors = Vec::new();

        for feed in &wiring.feeds {
            let (Some(producer), Some(consumer)) = (
                wiring.sigs.get(feed.producer.as_str()),
                wiring.sigs.get(feed.consumer.as_str()),
            ) else {
                continue;
            };
            let Some(param) = consumer
                .params
                .iter()
                .find(|p| p.name.as_str() == feed.label)
            else {
                continue;
            };
            if !ws.is_subtype(&producer.ret, &param.ty) {
                errors.push(PlanError::Fit {
                    feed: format!(
                        "{} → {}, into `{}`",
                        self.qualified(&feed.producer),
                        self.qualified(&feed.consumer),
                        feed.label
                    ),
                    from: producer.ret.to_string(),
                    to: param.ty.to_string(),
                });
            }
        }

        for plan in &self.plans {
            let Some(sig) = wiring.sigs.get(plan.as_str()) else {
                continue;
            };
            let Some(commits) = wait_of(&sig.ret) else {
                continue;
            };
            let latest = sig
                .params
                .iter()
                .filter_map(|p| Some((p.name.to_string(), wait_of(&p.ty)?)))
                .max_by_key(|(_, window)| window.max);
            let Some((input, due)) = latest else {
                continue;
            };
            if let (Some(commit_max), Some(due_max)) = (commits.max, due.max) {
                if commit_max < due_max {
                    errors.push(PlanError::ShortStep {
                        plan: self.qualified(plan),
                        commits,
                        input,
                        due,
                    });
                }
            }
        }

        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }
}

/// Reads a plan graph's value and checks it against the signatures in `ws`.
///
/// Returns every problem in the first stage that has any.
pub fn check(ws: &CheckedWorkspace, value: &Value) -> Result<(), Vec<PlanError>> {
    let plan = PlanGraph::from_value(value).map_err(|e| vec![e])?;
    plan.check(ws)
}

/// The window a future carries, if it carries one.
fn wait_of(ty: &Type) -> Option<Bounds> {
    match ty {
        Type::Bounded { wait, .. } => *wait,
        _ => None,
    }
}

/// Checks that `ty` is a future with a window that has a max, and returns the
/// window if it does.
fn window_of(ty: &Type, at: &str, errors: &mut Vec<PlanError>) -> Option<Bounds> {
    if ty.future_of().is_none() {
        errors.push(PlanError::NotAFuture {
            at: at.to_string(),
            ty: ty.to_string(),
        });
        return None;
    }
    match wait_of(ty) {
        None => {
            errors.push(PlanError::NoWindow {
                at: at.to_string(),
                ty: ty.to_string(),
            });
            None
        }
        Some(window) if window.max.is_none() => {
            errors.push(PlanError::OpenWindow {
                at: at.to_string(),
                ty: ty.to_string(),
            });
            None
        }
        Some(window) => Some(window),
    }
}

#[cfg(test)]
mod tests {
    use serde_json::{Value as Json, json};

    use super::*;
    use crate::check::check_workspace;
    use crate::ir::Workspace;

    /// The domain universe from the design: five plans for a field survey.
    fn survey_universe() -> Json {
        json!({
            "name": "survey",
            "types": [
                {"k": "struct", "name": "Forecast", "fields": [
                    {"name": "wind_ms", "ty": "f64"}, {"name": "rain_mm", "ty": "f64"}]},
                {"k": "struct", "name": "Route", "fields": [
                    {"name": "waypoints", "ty": "i64[0..]"}]},
                {"k": "struct", "name": "Imagery", "fields": [
                    {"name": "frames", "ty": "i64[0..]"}]},
                {"k": "struct", "name": "Orthomosaic", "fields": [
                    {"name": "pixels", "ty": "i64[0..]"}]},
                {"k": "struct", "name": "Report", "fields": [
                    {"name": "summary", "ty": "str"}]}
            ],
            "functions": [
                {"name": "forecast", "params": [],
                 "ret": "future<Forecast>[wait ..2000]"},
                {"name": "route",
                 "params": [{"name": "forecast", "ty": "future<Forecast>[wait ..2000]"}],
                 "ret": "future<Route>[wait ..5000]"},
                {"name": "fly",
                 "params": [{"name": "route", "ty": "future<Route>[wait ..5000]"}],
                 "ret": "future<Imagery>[wait ..605000]"},
                {"name": "stitch",
                 "params": [{"name": "fly", "ty": "future<Imagery>[wait ..605000]"}],
                 "ret": "future<Orthomosaic>[wait ..725000]"},
                {"name": "report",
                 "params": [
                    {"name": "stitch", "ty": "future<Orthomosaic>[wait ..725000]"},
                    {"name": "forecast", "ty": "future<Forecast>[wait ..2000]"}],
                 "ret": "future<Report>[wait ..730000]"}
            ]
        })
    }

    fn workspace(universes: Vec<Json>) -> CheckedWorkspace {
        let text = json!({ "universes": universes }).to_string();
        check_workspace(Workspace::from_json(&text).expect("reads"))
            .unwrap_or_else(|d| panic!("the workspace does not check: {:?}", d.errors))
    }

    /// The field survey, as the design writes it.
    fn field_survey() -> Json {
        json!({
            "universe": "survey",
            "origin": "2026-06-01T06:00:00Z",
            "plans": ["forecast", "route", "fly", "stitch", "report"],
            "tasks": ["fetch_forecast", "plan_route", "fly_field", "stitch_images", "write_report"],
            "actors": {"drone": {}, "mapper": {}, "planner": {}},
            "graph": {
                "name": "field_survey",
                "directed": true,
                "nodes": ["forecast", "route", "fly", "stitch", "report",
                          "fetch_forecast", "plan_route", "fly_field", "stitch_images", "write_report",
                          "drone", "mapper", "planner"],
                "edges": [
                    {"from": "forecast", "to": "route", "rel": "feeds", "label": "forecast"},
                    {"from": "route", "to": "fly", "rel": "feeds", "label": "route"},
                    {"from": "fly", "to": "stitch", "rel": "feeds", "label": "fly"},
                    {"from": "stitch", "to": "report", "rel": "feeds", "label": "stitch"},
                    {"from": "forecast", "to": "report", "rel": "feeds", "label": "forecast"},
                    {"from": "fetch_forecast", "to": "forecast", "rel": "realizes"},
                    {"from": "plan_route", "to": "route", "rel": "realizes"},
                    {"from": "fly_field", "to": "fly", "rel": "realizes"},
                    {"from": "stitch_images", "to": "stitch", "rel": "realizes"},
                    {"from": "write_report", "to": "report", "rel": "realizes"},
                    {"from": "planner", "to": "fetch_forecast", "rel": "performs"},
                    {"from": "planner", "to": "plan_route", "rel": "performs"},
                    {"from": "drone", "to": "fly_field", "rel": "performs"},
                    {"from": "mapper", "to": "stitch_images", "rel": "performs"},
                    {"from": "planner", "to": "write_report", "rel": "performs"}
                ],
                "root": "report",
                "root_reach": {"$tag": "to"}
            }
        })
    }

    fn verdict(universes: Vec<Json>, plan: &Json) -> Result<(), Vec<PlanError>> {
        let ws = workspace(universes);
        let value = Value::from_json(plan).expect("decodes");
        check(&ws, &value)
    }

    fn survey_function<'a>(survey: &'a mut Json, name: &str) -> &'a mut Json {
        survey["functions"]
            .as_array_mut()
            .expect("functions")
            .iter_mut()
            .find(|f| f["name"] == name)
            .expect("the function is declared")
    }

    fn drop_edge(plan: &mut Json, from: &str, to: &str) {
        let edges = plan["graph"]["edges"].as_array_mut().expect("edges");
        edges.retain(|e| !(e["from"] == from && e["to"] == to));
    }

    #[test]
    fn the_field_survey_checks_out() {
        assert_eq!(verdict(vec![survey_universe()], &field_survey()), Ok(()));
    }

    #[test]
    fn a_feed_whose_producer_outlasts_the_input_is_refused() {
        // Route commits to ..5500, but fly takes its route by ..5000.
        let mut survey = survey_universe();
        survey_function(&mut survey, "route")["ret"] = json!("future<Route>[wait ..5500]");

        let errors = verdict(vec![survey], &field_survey()).unwrap_err();
        assert_eq!(errors.len(), 1, "{errors:?}");
        let PlanError::Fit { feed, from, to } = &errors[0] else {
            panic!("expected a fit error, got {errors:?}");
        };
        assert_eq!(feed, "survey::route → survey::fly, into `route`");
        assert_eq!(from, "future<survey::Route>[wait ..5500]");
        assert_eq!(to, "future<survey::Route>[wait ..5000]");
    }

    #[test]
    fn a_plan_that_finishes_before_its_input_is_due_is_refused() {
        // Fly promises ..4000, but its input, the route, is due by ..5000.
        let mut survey = survey_universe();
        survey_function(&mut survey, "fly")["ret"] = json!("future<Imagery>[wait ..4000]");

        let errors = verdict(vec![survey], &field_survey()).unwrap_err();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(
            errors[0].to_string(),
            "survey::fly promises ..4000, but its input `route` is due by ..5000"
        );
    }

    #[test]
    fn a_loop_whose_windows_all_agree_is_refused_by_acyclicity() {
        // a consumes b and b consumes a, each committing to ..5000 with an input
        // budget of ..5000. Every window rule passes, so only the loop check
        // refuses it.
        let mut survey = survey_universe();
        let functions = survey["functions"].as_array_mut().expect("functions");
        functions.push(json!({"name": "a",
            "params": [{"name": "b", "ty": "future<Route>[wait ..5000]"}],
            "ret": "future<Route>[wait ..5000]"}));
        functions.push(json!({"name": "b",
            "params": [{"name": "a", "ty": "future<Route>[wait ..5000]"}],
            "ret": "future<Route>[wait ..5000]"}));

        let plan = json!({
            "universe": "survey",
            "origin": "2026-06-01T06:00:00Z",
            "plans": ["a", "b"],
            "tasks": ["task_a", "task_b"],
            "actors": {"runner": {}},
            "graph": {
                "name": "loop",
                "directed": true,
                "nodes": ["a", "b", "task_a", "task_b", "runner"],
                "edges": [
                    {"from": "b", "to": "a", "rel": "feeds", "label": "b"},
                    {"from": "a", "to": "b", "rel": "feeds", "label": "a"},
                    {"from": "task_a", "to": "a", "rel": "realizes"},
                    {"from": "task_b", "to": "b", "rel": "realizes"},
                    {"from": "runner", "to": "task_a", "rel": "performs"},
                    {"from": "runner", "to": "task_b", "rel": "performs"}
                ],
                "root": "a",
                "root_reach": {"$tag": "to"}
            }
        });

        let errors = verdict(vec![survey], &plan).unwrap_err();
        assert_eq!(
            errors,
            vec![PlanError::Cycle(vec![
                "survey::a".into(),
                "survey::b".into(),
                "survey::a".into()
            ])]
        );
    }

    #[test]
    fn a_parameter_nothing_feeds_is_refused() {
        // Report takes a forecast, but no feed fills it.
        let mut plan = field_survey();
        drop_edge(&mut plan, "forecast", "report");

        let errors = verdict(vec![survey_universe()], &plan).unwrap_err();
        assert_eq!(
            errors,
            vec![PlanError::Unfed {
                plan: "survey::report".into(),
                label: "forecast".into()
            }]
        );
    }

    #[test]
    fn a_task_with_two_performers_is_refused() {
        // The mapper also flies the drone's task. Both still reach the result,
        // so only the count is wrong.
        let mut plan = field_survey();
        plan["graph"]["edges"]
            .as_array_mut()
            .expect("edges")
            .push(json!({"from": "mapper", "to": "fly_field", "rel": "performs"}));

        let errors = verdict(vec![survey_universe()], &plan).unwrap_err();
        assert_eq!(
            errors,
            vec![PlanError::Performers {
                task: "fly_field".into(),
                count: 2
            }]
        );
    }

    #[test]
    fn an_input_with_no_max_is_refused() {
        let mut survey = survey_universe();
        survey_function(&mut survey, "fly")["params"][0]["ty"] = json!("future<Route>[wait 100..]");

        let errors = verdict(vec![survey], &field_survey()).unwrap_err();
        assert!(
            matches!(
                errors.as_slice(),
                [PlanError::OpenWindow { at, .. }] if at == "the input `route` of survey::fly"
            ),
            "{errors:?}"
        );
    }

    #[test]
    fn a_node_that_does_not_reach_the_result_is_refused_by_the_graph() {
        let mut plan = field_survey();
        plan["graph"]["nodes"]
            .as_array_mut()
            .expect("nodes")
            .push(json!("orphan"));

        let errors = verdict(vec![survey_universe()], &plan).unwrap_err();
        assert_eq!(
            errors,
            vec![PlanError::Graph(GraphError::NotReaching("orphan".into()))]
        );
    }

    #[test]
    fn an_unknown_relationship_is_refused() {
        let mut plan = field_survey();
        plan["graph"]["edges"][5]["rel"] = json!("owns");

        // Changing the realizes edge also leaves its task without a plan, so the
        // count is reported too.
        let errors = verdict(vec![survey_universe()], &plan).unwrap_err();
        assert!(
            errors.iter().any(|e| matches!(
                e,
                PlanError::UnknownRelation { rel, .. } if rel == "owns"
            )),
            "{errors:?}"
        );
    }
}
