//! Graphs: named nodes, and labelled relationships between them.
//!
//! The shape of a graph is what the `graph::Graph` type says. Four rules are not
//! expressible as types, and [`Graph::check`] states them: node names are unique
//! and every edge joins two nodes; a root, if there is one, is a node; `root_reach`
//! is given exactly when a directed graph has a root; and every node is reached
//! from the root, or reaches it, along the edges.
//!
//! Acyclicity is not among them. A layer that needs a graph to have no loops asks
//! for it with [`find_cycle`], as the plan layer does.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::value::Value;

/// Which way a directed graph's root reaches the rest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reach {
    /// The root reaches every node, along the edges.
    From,
    /// Every node reaches the root, along the edges.
    To,
}

/// A relationship from one node to another.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    /// The node the relationship starts at.
    pub from: String,
    /// The node the relationship ends at.
    pub to: String,
    /// What the relationship is, such as `feeds`.
    pub rel: String,
    /// Anything else the relationship names, such as a parameter.
    pub label: Option<String>,
}

/// Nodes, the edges between them, and what kind of graph that makes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    /// The graph's name.
    pub name: String,
    /// Whether the edges run one way.
    pub directed: bool,
    /// Every node, by name.
    pub nodes: Vec<String>,
    /// The relationships between nodes.
    pub edges: Vec<Edge>,
    /// The node the graph is rooted at, if it has one.
    pub root: Option<String>,
    /// For a directed graph with a root, which way the root's reach runs.
    pub root_reach: Option<Reach>,
}

/// What is wrong with a graph.
#[derive(thiserror::Error, Debug, Clone, PartialEq, Eq)]
pub enum GraphError {
    /// The value is not a graph at all.
    #[error("{0}")]
    Malformed(String),
    /// A node is named more than once.
    #[error("node `{0}` is named more than once")]
    DuplicateNode(String),
    /// An edge is given more than once. In an undirected graph, `a – b` and
    /// `b – a` are the same edge.
    #[error("the edge {0} is given more than once")]
    DuplicateEdge(String),
    /// An edge ends at a node the graph does not have.
    #[error("the edge {edge} ends at `{node}`, which is not a node")]
    UnknownEndpoint {
        /// The edge, as written.
        edge: String,
        /// The missing node.
        node: String,
    },
    /// The root is not one of the nodes.
    #[error("the root `{0}` is not a node")]
    UnknownRoot(String),
    /// `root_reach` is given, but the graph is not directed with a root.
    #[error("`root_reach` only applies to a directed graph with a root")]
    ReachNotApplicable,
    /// A directed graph has a root, but does not say which way its reach runs.
    #[error("a directed graph with a root must say which way its reach runs, in `root_reach`")]
    ReachMissing,
    /// A node the root does not reach, in a graph whose root reaches every node.
    #[error("`{0}` is not reached from the root")]
    NotReached(String),
    /// A node that does not reach the root, in a graph where every node must.
    #[error("`{0}` does not reach the root")]
    NotReaching(String),
    /// A node the root is not connected to, in an undirected graph.
    #[error("`{0}` is not connected to the root")]
    NotConnected(String),
}

/// Which way a walk over a graph follows its edges.
#[derive(Clone, Copy)]
enum Walk {
    /// Along the edges, from start to end.
    Forwards,
    /// Against the edges, from end to start.
    Backwards,
    /// Either way, as an undirected graph's edges hold.
    Both,
}

impl Graph {
    /// Checks the rules a graph's shape cannot state.
    ///
    /// Names, edges and the root are checked first, and rootedness only once they
    /// hold, since a walk over a graph with dangling edges says nothing useful.
    pub fn check(&self) -> Result<(), Vec<GraphError>> {
        let shape = self.check_shape();
        if !shape.is_empty() {
            return Err(shape);
        }
        let rooted = self.check_rooted();
        if rooted.is_empty() {
            Ok(())
        } else {
            Err(rooted)
        }
    }

    /// Reads a graph out of a value of type `graph::Graph`.
    pub fn from_value(value: &Value) -> Result<Graph, GraphError> {
        let edges = items(value, "edges")
            .map_err(GraphError::Malformed)?
            .iter()
            .map(edge_from_value)
            .collect::<Result<Vec<_>, _>>()
            .map_err(GraphError::Malformed)?;
        Ok(Graph {
            name: text(value, "name").map_err(GraphError::Malformed)?,
            directed: flag(value, "directed").map_err(GraphError::Malformed)?,
            nodes: texts(value, "nodes").map_err(GraphError::Malformed)?,
            edges,
            root: optional_text(value, "root").map_err(GraphError::Malformed)?,
            root_reach: reach_of(value).map_err(GraphError::Malformed)?,
        })
    }

    /// Rules one to three: names, edges, and whether `root_reach` agrees with
    /// the graph's kind.
    fn check_shape(&self) -> Vec<GraphError> {
        let mut errors = Vec::new();

        let mut named: HashSet<&str> = HashSet::new();
        for node in &self.nodes {
            if !named.insert(node.as_str()) {
                errors.push(GraphError::DuplicateNode(node.clone()));
            }
        }

        for edge in &self.edges {
            for end in [&edge.from, &edge.to] {
                if !named.contains(end.as_str()) {
                    errors.push(GraphError::UnknownEndpoint {
                        edge: describe_edge(edge, self.directed),
                        node: end.clone(),
                    });
                }
            }
        }

        let mut seen: HashSet<(&str, &str, &str, Option<&str>)> = HashSet::new();
        for edge in &self.edges {
            let (a, b) = if self.directed || edge.from <= edge.to {
                (edge.from.as_str(), edge.to.as_str())
            } else {
                (edge.to.as_str(), edge.from.as_str())
            };
            if !seen.insert((a, b, edge.rel.as_str(), edge.label.as_deref())) {
                errors.push(GraphError::DuplicateEdge(describe_edge(
                    edge,
                    self.directed,
                )));
            }
        }

        if let Some(root) = &self.root {
            if !named.contains(root.as_str()) {
                errors.push(GraphError::UnknownRoot(root.clone()));
            }
        }

        match (self.directed && self.root.is_some(), self.root_reach) {
            (true, None) => errors.push(GraphError::ReachMissing),
            (false, Some(_)) => errors.push(GraphError::ReachNotApplicable),
            _ => {}
        }

        errors
    }

    /// Rule four: every node is reached from the root, reaches it, or is
    /// connected to it, as the graph's kind says.
    fn check_rooted(&self) -> Vec<GraphError> {
        let Some(root) = self.root.as_deref() else {
            return Vec::new();
        };
        let (walk, missing): (Walk, fn(String) -> GraphError) =
            match (self.directed, self.root_reach) {
                (true, Some(Reach::From)) => (Walk::Forwards, GraphError::NotReached),
                (true, Some(Reach::To)) => (Walk::Backwards, GraphError::NotReaching),
                (false, _) => (Walk::Both, GraphError::NotConnected),
                // A directed graph with a root and no reach is refused by the shape
                // rules, so nothing gets this far without one.
                (true, None) => return Vec::new(),
            };

        let reached = self.walk_from(root, walk);
        self.nodes
            .iter()
            .filter(|node| !reached.contains(node.as_str()))
            .map(|node| missing(node.clone()))
            .collect()
    }

    /// Every node reached from `start` by following the edges in `walk`'s
    /// direction, `start` included.
    fn walk_from<'a>(&'a self, start: &'a str, walk: Walk) -> HashSet<&'a str> {
        let mut next: HashMap<&str, Vec<&str>> = HashMap::new();
        for edge in &self.edges {
            let (from, to) = (edge.from.as_str(), edge.to.as_str());
            match walk {
                Walk::Forwards => next.entry(from).or_default().push(to),
                Walk::Backwards => next.entry(to).or_default().push(from),
                Walk::Both => {
                    next.entry(from).or_default().push(to);
                    next.entry(to).or_default().push(from);
                }
            }
        }

        let mut reached: HashSet<&str> = HashSet::from([start]);
        let mut queue: VecDeque<&str> = VecDeque::from([start]);
        while let Some(node) = queue.pop_front() {
            for &further in next.get(node).into_iter().flatten() {
                if reached.insert(further) {
                    queue.push_back(further);
                }
            }
        }
        reached
    }
}

/// Finds a loop among directed edges, if there is one, as the nodes round it in
/// the direction the edges run: `a → b → a` comes back as `["a", "b", "a"]`.
///
/// Nodes that nothing points at are taken off repeatedly (Kahn's algorithm). What
/// is left has a loop, since each node left is pointed at from another node left,
/// so following those pointers back from any one of them must close a loop. Every
/// node and every edge end must appear in `nodes` or `edges`.
pub fn find_cycle<'a>(nodes: &[&'a str], edges: &[(&'a str, &'a str)]) -> Option<Vec<&'a str>> {
    let mut waiting: HashMap<&str, usize> = nodes.iter().map(|node| (*node, 0)).collect();
    let mut after: HashMap<&str, Vec<&str>> = HashMap::new();
    let mut before: HashMap<&str, Vec<&str>> = HashMap::new();
    for &(from, to) in edges {
        *waiting.entry(to).or_insert(0) += 1;
        after.entry(from).or_default().push(to);
        before.entry(to).or_default().push(from);
    }

    let mut ready: VecDeque<&str> = waiting
        .iter()
        .filter(|(_, count)| **count == 0)
        .map(|(node, _)| *node)
        .collect();
    let mut removed: HashSet<&str> = HashSet::new();
    while let Some(node) = ready.pop_front() {
        removed.insert(node);
        for &next in after.get(node).into_iter().flatten() {
            let count = waiting
                .get_mut(next)
                .expect("every edge end was counted above");
            *count -= 1;
            if *count == 0 {
                ready.push_back(next);
            }
        }
    }
    if removed.len() == waiting.len() {
        return None;
    }

    // Every node left has a predecessor left, so walking back must close a loop.
    let start = nodes.iter().copied().find(|node| !removed.contains(node))?;
    let mut trail: Vec<&str> = vec![start];
    loop {
        let last = *trail.last()?;
        let prev = before
            .get(last)?
            .iter()
            .copied()
            .find(|pred| !removed.contains(pred))?;
        if let Some(at) = trail.iter().position(|node| *node == prev) {
            // `trail[at]` is followed, going forwards, by `trail[last]`, then the
            // rest of the trail in reverse, back round to `trail[at]`.
            let mut cycle = vec![trail[at]];
            cycle.extend(trail[at + 1..].iter().rev().copied());
            cycle.push(trail[at]);
            return Some(cycle);
        }
        trail.push(prev);
    }
}

/// An edge as the people reading a check's output would write it.
pub(crate) fn describe_edge(edge: &Edge, directed: bool) -> String {
    let arrow = if directed { "→" } else { "–" };
    match &edge.label {
        Some(label) => format!(
            "`{}` {arrow} `{}` ({}, {label})",
            edge.from, edge.to, edge.rel
        ),
        None => format!("`{}` {arrow} `{}` ({})", edge.from, edge.to, edge.rel),
    }
}

fn edge_from_value(value: &Value) -> Result<Edge, String> {
    Ok(Edge {
        from: text(value, "from")?,
        to: text(value, "to")?,
        rel: text(value, "rel")?,
        label: optional_text(value, "label")?,
    })
}

fn reach_of(value: &Value) -> Result<Option<Reach>, String> {
    match value.get("root_reach") {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Variant { tag, .. }) => match tag.as_str() {
            "from" => Ok(Some(Reach::From)),
            "to" => Ok(Some(Reach::To)),
            other => Err(format!("`root_reach` is `from` or `to`, not `{other}`")),
        },
        Some(other) => Err(format!(
            "`root_reach` should be a variant, not {}",
            other.kind_name()
        )),
    }
}

/// One field of a record. Reading values of a declared type is done before this
/// runs, so these only guard against being handed something else.
pub(crate) fn field<'a>(value: &'a Value, name: &str) -> Result<&'a Value, String> {
    value
        .get(name)
        .ok_or_else(|| format!("field `{name}` is missing"))
}

pub(crate) fn text(value: &Value, name: &str) -> Result<String, String> {
    match field(value, name)? {
        Value::Str(s) => Ok(s.clone()),
        other => Err(format!(
            "field `{name}` should be a string, not {}",
            other.kind_name()
        )),
    }
}

pub(crate) fn optional_text(value: &Value, name: &str) -> Result<Option<String>, String> {
    match value.get(name) {
        None | Some(Value::Null) => Ok(None),
        Some(_) => text(value, name).map(Some),
    }
}

pub(crate) fn flag(value: &Value, name: &str) -> Result<bool, String> {
    match field(value, name)? {
        Value::Bool(b) => Ok(*b),
        other => Err(format!(
            "field `{name}` should be a boolean, not {}",
            other.kind_name()
        )),
    }
}

pub(crate) fn items<'a>(value: &'a Value, name: &str) -> Result<&'a [Value], String> {
    match field(value, name)? {
        Value::List(items) => Ok(items.as_slice()),
        other => Err(format!(
            "field `{name}` should be a list, not {}",
            other.kind_name()
        )),
    }
}

pub(crate) fn texts(value: &Value, name: &str) -> Result<Vec<String>, String> {
    items(value, name)?
        .iter()
        .map(|item| match item {
            Value::Str(s) => Ok(s.clone()),
            other => Err(format!(
                "`{name}` should hold strings, not {}",
                other.kind_name()
            )),
        })
        .collect()
}

/// The keys of a map, whether the value was read as a map or as a record.
pub(crate) fn keys(value: &Value, name: &str) -> Result<Vec<String>, String> {
    match field(value, name)? {
        Value::Map(entries) => entries
            .iter()
            .map(|(key, _)| match key {
                Value::Str(s) => Ok(s.clone()),
                other => Err(format!(
                    "the keys of `{name}` should be strings, not {}",
                    other.kind_name()
                )),
            })
            .collect(),
        Value::Record(fields) => Ok(fields.keys().cloned().collect()),
        other => Err(format!(
            "field `{name}` should be a map, not {}",
            other.kind_name()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(
        directed: bool,
        nodes: &[&str],
        edges: &[(&str, &str)],
        root: Option<&str>,
        reach: Option<Reach>,
    ) -> Graph {
        Graph {
            name: "g".into(),
            directed,
            nodes: nodes.iter().map(|n| n.to_string()).collect(),
            edges: edges
                .iter()
                .map(|(from, to)| Edge {
                    from: from.to_string(),
                    to: to.to_string(),
                    rel: "rel".into(),
                    label: None,
                })
                .collect(),
            root: root.map(String::from),
            root_reach: reach,
        }
    }

    #[test]
    fn a_directed_tree_reached_from_its_root_checks() {
        let tree = graph(
            true,
            &["root", "docs", "src"],
            &[("root", "docs"), ("root", "src")],
            Some("root"),
            Some(Reach::From),
        );
        assert_eq!(tree.check(), Ok(()));
    }

    #[test]
    fn an_undirected_relationship_connected_to_its_root_checks() {
        let team = graph(
            false,
            &["ana", "ben", "cal"],
            &[("ana", "ben"), ("ben", "cal")],
            Some("ana"),
            None,
        );
        assert_eq!(team.check(), Ok(()));
    }

    #[test]
    fn an_undirected_graph_with_a_reach_is_refused() {
        let team = graph(
            false,
            &["ana", "ben"],
            &[("ana", "ben")],
            Some("ana"),
            Some(Reach::To),
        );
        assert_eq!(team.check(), Err(vec![GraphError::ReachNotApplicable]));
    }

    #[test]
    fn a_directed_rooted_graph_must_say_its_reach() {
        let tree = graph(
            true,
            &["root", "docs"],
            &[("root", "docs")],
            Some("root"),
            None,
        );
        assert_eq!(tree.check(), Err(vec![GraphError::ReachMissing]));
    }

    #[test]
    fn a_node_named_twice_is_refused() {
        let g = graph(true, &["a", "a"], &[], None, None);
        assert_eq!(g.check(), Err(vec![GraphError::DuplicateNode("a".into())]));
    }

    #[test]
    fn an_undirected_edge_given_both_ways_is_one_edge_twice() {
        let g = graph(false, &["a", "b"], &[("a", "b"), ("b", "a")], None, None);
        let errors = g.check().unwrap_err();
        assert!(matches!(errors.as_slice(), [GraphError::DuplicateEdge(_)]));
    }

    #[test]
    fn the_same_pair_in_a_directed_graph_is_two_edges() {
        let g = graph(true, &["a", "b"], &[("a", "b"), ("b", "a")], None, None);
        assert_eq!(g.check(), Ok(()));
    }

    #[test]
    fn an_edge_to_a_missing_node_is_refused() {
        let g = graph(true, &["a"], &[("a", "b")], None, None);
        let errors = g.check().unwrap_err();
        assert!(matches!(
            errors.as_slice(),
            [GraphError::UnknownEndpoint { node, .. }] if node == "b"
        ));
    }

    #[test]
    fn a_node_the_root_does_not_reach_is_refused() {
        let g = graph(
            true,
            &["root", "docs", "lost"],
            &[("root", "docs")],
            Some("root"),
            Some(Reach::From),
        );
        assert_eq!(g.check(), Err(vec![GraphError::NotReached("lost".into())]));
    }

    #[test]
    fn a_node_that_does_not_reach_a_root_it_must_reach_is_refused() {
        let g = graph(
            true,
            &["result", "a", "b"],
            &[("a", "result"), ("b", "a")],
            Some("result"),
            Some(Reach::To),
        );
        assert_eq!(g.check(), Ok(()));

        let stray = graph(
            true,
            &["result", "a", "stray"],
            &[("a", "result")],
            Some("result"),
            Some(Reach::To),
        );
        assert_eq!(
            stray.check(),
            Err(vec![GraphError::NotReaching("stray".into())])
        );
    }

    #[test]
    fn an_undirected_node_outside_the_root_component_is_refused() {
        let g = graph(false, &["a", "b", "c"], &[("a", "b")], Some("a"), None);
        assert_eq!(g.check(), Err(vec![GraphError::NotConnected("c".into())]));
    }

    #[test]
    fn a_dag_has_no_cycle() {
        let found = find_cycle(&["a", "b", "c"], &[("a", "b"), ("a", "c"), ("b", "c")]);
        assert_eq!(found, None);
    }

    #[test]
    fn a_two_node_loop_is_found_in_the_direction_of_the_edges() {
        let found = find_cycle(&["a", "b"], &[("b", "a"), ("a", "b")]);
        assert_eq!(found, Some(vec!["a", "b", "a"]));
    }

    #[test]
    fn a_node_feeding_itself_is_a_cycle() {
        assert_eq!(find_cycle(&["a"], &[("a", "a")]), Some(vec!["a", "a"]));
    }

    #[test]
    fn a_loop_is_found_past_nodes_that_lead_into_it() {
        // d feeds into the loop a → b → c → a, and is not part of it.
        let nodes = ["d", "a", "b", "c"];
        let edges = [("d", "a"), ("a", "b"), ("b", "c"), ("c", "a")];
        assert_eq!(find_cycle(&nodes, &edges), Some(vec!["a", "b", "c", "a"]));
    }
}
