//! Checking a workspace, and what you get once it passes.
//!
//! [`check_workspace`] takes a workspace as written and returns a
//! [`CheckedWorkspace`]: the same declarations, normalized, with every
//! reference resolved, every inheritance chain validated and flattened, and
//! every declaration given a structural address. Everything downstream — the
//! runtime, the backends, bridge derivation — works from a checked workspace,
//! so none of them has to re-litigate whether the declarations make sense.
//!
//! Problems accumulate rather than stopping the check, because fixing them one
//! at a time is a poor way to spend an afternoon. Passes that would need to
//! chase a reference that does not exist are skipped, so a single unresolved
//! name does not produce a page of consequences.

mod apply;
mod bounds;
mod budget;
mod cost;
mod effects;
pub mod error;
mod expr;
mod inherit;
mod links;
mod refine;
mod resolve;
mod shape;
mod subst;
mod subtype;
mod variance;

use std::collections::HashMap;

use crate::canon::hash::{TypeId, decl_hash, sig_hash};
use crate::canon::normalize::normalize_workspace;
use crate::canon::words::AliasIndex;
use crate::ident::{Ident, QualifiedName};
use crate::ir::{Field, FunctionSig, TypeDef, TypeRef, Workspace};

pub use apply::CallError;
pub use error::{CheckError, CheckErrorKind, Diagnostics, PathSeg, TypePath};
pub(crate) use shape::numberings;
pub use shape::{View, ViewParseError};
pub use subst::{Subst, bind, substitute, substitute_ref};
pub use subtype::SubtypeFailure;
pub use variance::Variance;

/// A position in a checked workspace's declaration table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DefIx(pub(crate) usize);

/// A position in a checked workspace's signature table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SigIx(pub(crate) usize);

/// What the checker learned about one declaration.
pub(crate) struct DefEntry {
    pub(crate) name: QualifiedName,
    /// Where the declaration lives: universe index, then index within it.
    pub(crate) loc: (usize, usize),
    /// Every supertype, transitively, expressed using this declaration's own
    /// generic parameters so that arguments can be substituted at a use site.
    pub(crate) ancestors: Vec<TypeRef>,
    /// Every field including inherited ones, parents first, with overrides
    /// applied where they were declared.
    pub(crate) flat_fields: Vec<Field>,
    /// How each generic parameter may vary, in declaration order. Empty until
    /// inheritance is flattened, since inherited fields are occurrences too.
    pub(crate) variance: Vec<Variance>,
    pub(crate) decl: TypeId,
    pub(crate) shape: Option<TypeId>,
}

/// Another signature that states the same proposition, and how a call to one
/// becomes a call to the other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reordering {
    /// The equivalent signature.
    pub sig: QualifiedName,
    /// `order[j]` is which of the caller's arguments becomes that signature's
    /// `j`th: the reordering a call needs, and nothing else, since an
    /// equivalence only pairs parameters that hold the same data.
    pub order: Vec<usize>,
}

impl Reordering {
    /// Puts a call's arguments in the order the other signature takes them.
    pub fn apply<T: Clone>(&self, args: &[T]) -> Vec<T> {
        self.order.iter().map(|&i| args[i].clone()).collect()
    }
}

/// What the checker learned about one signature.
pub(crate) struct SigEntry {
    pub(crate) name: QualifiedName,
    pub(crate) loc: (usize, usize),
    pub(crate) hash: TypeId,
}

/// A workspace that has passed the checker.
///
/// Immutable, and cheap to share: the runtime holds one behind an `Arc` and the
/// backends walk it directly.
pub struct CheckedWorkspace {
    ws: Workspace,
    pub(crate) defs: Vec<DefEntry>,
    def_index: HashMap<QualifiedName, DefIx>,
    pub(crate) sigs: Vec<SigEntry>,
    sig_index: HashMap<QualifiedName, SigIx>,
    /// Every declaration's address under each view, by [`View::index`].
    addresses: [shape::Addresses; 3],
    /// Every signature's address under each view, by [`View::index`].
    sig_addresses: [shape::Addresses; 3],
    /// For each signature, the others an equivalence link says are the same
    /// proposition, and how to put its arguments in their order.
    equivalents: HashMap<QualifiedName, Vec<Reordering>>,
    refiners: HashMap<QualifiedName, Vec<QualifiedName>>,
    warnings: Vec<CheckError>,
}

/// Checks a workspace, returning it in usable form or saying why not.
pub fn check_workspace(ws: Workspace) -> Result<CheckedWorkspace, Diagnostics> {
    let mut diags = Diagnostics::default();
    let mut checked = CheckedWorkspace::skeleton(normalize_workspace(ws), &mut diags);

    resolve::run(&checked, &mut diags);
    // Later passes chase references. If one does not resolve, chasing it would
    // produce a page of consequences for a single typo.
    if !diags.is_ok() {
        return Err(diags);
    }

    inherit::build(&mut checked, &mut diags);
    if !diags.is_ok() {
        return Err(diags);
    }
    // Everything from here on may ask whether one type fits another, and a
    // generic's arguments fit according to its variance.
    variance::compute(&mut checked);

    inherit::verify(&checked, &mut diags);
    bounds::verify(&checked, &mut diags);
    refine::verify(&mut checked, &mut diags);
    cost::verify(&checked, &mut diags);
    budget::verify(&checked, &mut diags);
    effects::verify(&checked, &mut diags);
    expr::verify(&checked, &mut diags);
    // Structural addresses come before link checking, which uses them to decide
    // whether a link claiming two types are identical is telling the truth.
    shape::compute(&mut checked);
    // An equivalence may leave its pairing to be worked out, and the rest of
    // the checker should see the pairing rather than the gap.
    links::settle(&mut checked, &mut diags);
    links::verify(&checked, &mut diags);

    if !diags.is_ok() {
        return Err(diags);
    }
    // A workspace can be perfectly usable and still have something worth
    // saying about it — a bridge that quietly drops a field, say. Passing the
    // check must not be what silences that.
    checked.warnings = diags.warnings;
    Ok(checked)
}

impl CheckedWorkspace {
    /// Builds the lookup tables and reports names that collide.
    fn skeleton(ws: Workspace, diags: &mut Diagnostics) -> Self {
        let mut defs = Vec::new();
        let mut def_index = HashMap::new();
        let mut sigs = Vec::new();
        let mut sig_index = HashMap::new();
        let mut seen_universes: HashMap<&Ident, ()> = HashMap::new();

        for (ui, universe) in ws.universes.iter().enumerate() {
            let at = TypePath::root().then(PathSeg::Universe(universe.name.clone()));
            if seen_universes.insert(&universe.name, ()).is_some() {
                diags.error(
                    CheckErrorKind::DuplicateUniverse(universe.name.clone()),
                    at.clone(),
                );
            }

            for (di, def) in universe.types.iter().enumerate() {
                let name = QualifiedName::new(universe.name.clone(), def.name().clone());
                if def_index.contains_key(&name) {
                    diags.error(
                        CheckErrorKind::DuplicateDef(def.name().clone()),
                        at.then(PathSeg::Def(def.name().clone())),
                    );
                    continue;
                }
                def_index.insert(name.clone(), DefIx(defs.len()));
                defs.push(DefEntry {
                    name,
                    loc: (ui, di),
                    ancestors: Vec::new(),
                    flat_fields: Vec::new(),
                    variance: Vec::new(),
                    decl: decl_hash(def),
                    shape: None,
                });
            }

            for (fi, sig) in universe.functions.iter().enumerate() {
                let name = QualifiedName::new(universe.name.clone(), sig.name.clone());
                if sig_index.contains_key(&name) {
                    diags.error(
                        CheckErrorKind::DuplicateFunction(sig.name.clone()),
                        at.then(PathSeg::Sig(sig.name.clone())),
                    );
                    continue;
                }
                sig_index.insert(name.clone(), SigIx(sigs.len()));
                sigs.push(SigEntry {
                    name,
                    loc: (ui, fi),
                    hash: sig_hash(sig),
                });
            }
        }

        Self {
            ws,
            defs,
            def_index,
            sigs,
            sig_index,
            addresses: Default::default(),
            sig_addresses: Default::default(),
            equivalents: HashMap::new(),
            refiners: HashMap::new(),
            warnings: Vec::new(),
        }
    }

    /// The normalized workspace.
    pub fn workspace(&self) -> &Workspace {
        &self.ws
    }

    /// Things worth knowing that did not stop the workspace being usable.
    pub fn warnings(&self) -> &[CheckError] {
        &self.warnings
    }

    /// Every declaration's qualified name, in checked order.
    pub fn def_names(&self) -> impl Iterator<Item = &QualifiedName> {
        self.defs.iter().map(|d| &d.name)
    }

    /// Every signature's qualified name, in checked order.
    pub fn sig_names(&self) -> impl Iterator<Item = &QualifiedName> {
        self.sigs.iter().map(|s| &s.name)
    }

    /// Where a name is in the declaration table.
    pub fn resolve(&self, name: &QualifiedName) -> Option<DefIx> {
        self.def_index.get(name).copied()
    }

    /// Where a name is in the signature table.
    pub fn resolve_sig(&self, name: &QualifiedName) -> Option<SigIx> {
        self.sig_index.get(name).copied()
    }

    /// The declaration at a position.
    pub fn def_at(&self, ix: DefIx) -> &TypeDef {
        let (u, d) = self.defs[ix.0].loc;
        &self.ws.universes[u].types[d]
    }

    /// The signature at a position.
    pub fn sig_at(&self, ix: SigIx) -> &FunctionSig {
        let (u, f) = self.sigs[ix.0].loc;
        &self.ws.universes[u].functions[f]
    }

    /// The name of the declaration at a position.
    pub fn def_name(&self, ix: DefIx) -> &QualifiedName {
        &self.defs[ix.0].name
    }

    /// The name of the signature at a position.
    pub fn sig_name(&self, ix: SigIx) -> &QualifiedName {
        &self.sigs[ix.0].name
    }

    /// A declaration, by name.
    pub fn def(&self, name: &QualifiedName) -> Option<&TypeDef> {
        self.resolve(name).map(|ix| self.def_at(ix))
    }

    /// A signature, by name.
    pub fn sig(&self, name: &QualifiedName) -> Option<&FunctionSig> {
        self.resolve_sig(name).map(|ix| self.sig_at(ix))
    }

    /// Every field of a struct or interface, inherited ones included.
    pub fn flat_fields(&self, name: &QualifiedName) -> Option<&[Field]> {
        self.resolve(name)
            .map(|ix| self.defs[ix.0].flat_fields.as_slice())
    }

    /// How each of a declaration's generic arguments may vary, in parameter
    /// order.
    ///
    /// Inferred from where each parameter occurs, not declared.
    pub fn variance_of(&self, name: &QualifiedName) -> Option<&[Variance]> {
        self.resolve(name)
            .map(|ix| self.defs[ix.0].variance.as_slice())
    }

    /// The address of a declaration as authored.
    pub fn decl_hash(&self, name: &QualifiedName) -> Option<TypeId> {
        self.resolve(name).map(|ix| self.defs[ix.0].decl)
    }

    /// The structural address of a declaration: what it is, with names erased.
    ///
    /// Two declarations in different universes, called different things, share
    /// this address exactly when they describe the same data.
    pub fn shape_hash(&self, name: &QualifiedName) -> Option<TypeId> {
        self.resolve(name).and_then(|ix| self.defs[ix.0].shape)
    }

    /// The address of a proposition.
    pub fn sig_hash(&self, name: &QualifiedName) -> Option<TypeId> {
        self.resolve_sig(name).map(|ix| self.sigs[ix.0].hash)
    }

    /// Every declaration sharing a structural address.
    ///
    /// More than one means the same data is described in more than one place —
    /// which is where a bridge suggests itself.
    pub fn defs_with_shape(&self, shape: &TypeId) -> &[QualifiedName] {
        self.defs_with_address(View::Keyed, shape)
    }

    /// A declaration's address under a view.
    ///
    /// Keyed, this is its [shape](Self::shape_hash). Positional, two structs
    /// share it when the same types sit in the same places whatever they are
    /// called. As a bag, when some renaming and reordering of one is the other.
    pub fn address(&self, name: &QualifiedName, view: View) -> Option<TypeId> {
        self.addresses[view.index()].by_name.get(name).copied()
    }

    /// Every declaration sharing an address under a view.
    pub fn defs_with_address(&self, view: View, address: &TypeId) -> &[QualifiedName] {
        self.addresses[view.index()]
            .index
            .get(address)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    /// A proposition's address under a view.
    ///
    /// Unlike [`sig_hash`](Self::sig_hash), which is what an implementation
    /// pins itself to and follows references by name, these are structural:
    /// each parameter is compared by the data it holds. The view says whether
    /// the parameters are compared by name, by position, or as a bag.
    pub fn sig_address(&self, name: &QualifiedName, view: View) -> Option<TypeId> {
        self.sig_addresses[view.index()].by_name.get(name).copied()
    }

    /// Every proposition sharing an address under a view.
    pub fn sigs_with_address(&self, view: View, address: &TypeId) -> &[QualifiedName] {
        self.sig_addresses[view.index()]
            .index
            .get(address)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    /// Signatures that strengthen this one, and so whose proofs also prove it.
    pub fn refiners_of(&self, name: &QualifiedName) -> &[QualifiedName] {
        self.refiners
            .get(name)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    /// Signatures a declared equivalence says are this same proposition, with
    /// its parameters renamed and reordered, and how to reorder a call to this
    /// one into a call to each of them.
    pub fn equivalents_of(&self, name: &QualifiedName) -> &[Reordering] {
        self.equivalents
            .get(name)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    /// What a type holds, as an address: two types share one exactly when they
    /// accept the same values, whatever their declarations are called.
    ///
    /// `generics` are the generic parameters in scope.
    pub(crate) fn data_address(&self, t: &crate::ir::Type, generics: &[Ident]) -> TypeId {
        shape::data_address(self, t, generics)
    }

    /// Whether a link joins two signatures rather than two types.
    ///
    /// Only an equivalence can: it says two propositions are one, up to what
    /// their parameters are called and the order they come in.
    pub fn joins_signatures(&self, link: &crate::link::Link) -> bool {
        matches!(link.kind, crate::link::LinkKind::Equivalent { .. })
            && self.def(&link.from).is_none()
            && self.sig(&link.from).is_some()
    }

    /// Every proposition sharing an address.
    ///
    /// More than one means two universes are asking for the same thing under
    /// different names — an HTTP request declared in two places is one
    /// proposition, however each of them spells it.
    pub fn sigs_with_hash(&self, hash: &TypeId) -> Vec<&QualifiedName> {
        self.sigs
            .iter()
            .filter(|s| s.hash == *hash)
            .map(|s| &s.name)
            .collect()
    }

    /// Word aliases for everything in this workspace that has an address.
    ///
    /// Shortening is relative to what is loaded: an alias is as short as it can
    /// be while still picking out one thing here.
    ///
    /// Propositions are in here alongside declarations, in one index rather
    /// than two. The words are a handle a person says out loud, and a handle
    /// that means one thing in one sentence and another in the next is not a
    /// handle. Sharing the index costs a little alias length and buys the
    /// guarantee that three words name one thing.
    pub fn alias_index(&self) -> AliasIndex {
        AliasIndex::new(
            self.defs
                .iter()
                .filter_map(|d| d.shape)
                .chain(self.sigs.iter().map(|s| s.hash)),
        )
    }

    /// Word aliases for every address under one view, declarations and
    /// propositions together, as [`alias_index`](Self::alias_index) does for
    /// shapes.
    ///
    /// Two things given the same words here are the same under that view: the
    /// same data in the same places, or the same data under any names in any
    /// order.
    pub fn alias_index_under(&self, view: View) -> AliasIndex {
        AliasIndex::new(
            self.addresses[view.index()]
                .by_name
                .values()
                .chain(self.sig_addresses[view.index()].by_name.values())
                .copied(),
        )
    }

    /// The declaration a reference points at, if it points at anything.
    pub fn ref_target_of(&self, r: &TypeRef) -> Option<QualifiedName> {
        self.ref_target(r)
    }

    /// The declaration a reference points at, if it points at anything.
    pub(crate) fn ref_target(&self, r: &TypeRef) -> Option<QualifiedName> {
        Some(QualifiedName::new(r.universe.clone()?, r.name.clone()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(json: &str) -> Result<CheckedWorkspace, Diagnostics> {
        check_workspace(Workspace::from_json(json).expect("reads"))
    }

    /// The one-line summary of the first error, for readable assertions.
    fn first_error(json: &str) -> String {
        check(json).err().expect("should not check").errors[0].to_string()
    }

    #[test]
    fn a_workspace_with_nothing_wrong_checks() {
        let ws = check(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Shape","fields":[{"name":"id","ty":"str"}]}]}]}"#,
        )
        .expect("checks");
        assert_eq!(ws.def_names().count(), 1);
    }

    #[test]
    fn two_declarations_with_one_name_are_reported() {
        let msg = first_error(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[]},
                {"k":"struct","name":"S","fields":[]}]}]}"#,
        );
        assert!(msg.contains("declared more than once"), "{msg}");
    }

    #[test]
    fn declarations_are_reachable_by_name_after_checking() {
        let ws = check(
            r#"{"universes":[{"name":"geo","types":[
                {"k":"struct","name":"Point","fields":[
                    {"name":"x","ty":"float"},{"name":"y","ty":"float"}]}]}]}"#,
        )
        .expect("checks");
        let point: QualifiedName = "geo::Point".parse().unwrap();
        assert!(ws.def(&point).is_some());
        assert_eq!(ws.flat_fields(&point).unwrap().len(), 2);
        assert!(ws.shape_hash(&point).is_some());
    }
}
