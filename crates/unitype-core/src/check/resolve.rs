//! Resolution: every name means something, and means it here.

use std::collections::{HashMap, HashSet};

use crate::check::error::{CheckErrorKind, Diagnostics, PathSeg, TypePath, describe};
use crate::check::{CheckedWorkspace, DefIx};
use crate::ident::Ident;
use crate::ir::{Type, TypeDef, TypeParamDecl, TypeRef};

/// The generic parameters in scope, each with the arity it was declared with:
/// zero for an ordinary type, one for a type constructor.
type Scope = HashMap<Ident, u32>;

fn scope_of(params: &[TypeParamDecl]) -> Scope {
    params.iter().map(|p| (p.name.clone(), p.arity)).collect()
}

/// Checks that every reference resolves, every generic use has the right number
/// of arguments, every parameter is bound, and no alias expands forever.
pub(crate) fn run(ws: &CheckedWorkspace, diags: &mut Diagnostics) {
    for (ui, universe) in ws.workspace().universes.iter().enumerate() {
        let at = TypePath::root().then(PathSeg::Universe(universe.name.clone()));

        for def in &universe.types {
            let path = at.then(PathSeg::Def(def.name().clone()));
            let scope = scope_of(def.params());
            check_bounds(ws, def.params(), &path, diags);

            match def {
                TypeDef::Struct(d) => {
                    check_unique_fields(d.fields.iter().map(|f| &f.name), &path, diags);
                    if let Some(parent) = &d.extends {
                        check_ref(ws, parent, &path.then(PathSeg::Extends), diags);
                    }
                    for (i, iface) in d.implements.iter().enumerate() {
                        check_ref(ws, iface, &path.then(PathSeg::Implements(i)), diags);
                    }
                    for field in &d.fields {
                        let at = path.then(PathSeg::Field(field.name.clone()));
                        check_type(ws, &field.ty, &scope, &at, diags);
                    }
                }
                TypeDef::Interface(d) => {
                    check_unique_fields(d.fields.iter().map(|f| &f.name), &path, diags);
                    for (i, parent) in d.extends.iter().enumerate() {
                        check_ref(ws, parent, &path.then(PathSeg::Implements(i)), diags);
                    }
                    for field in &d.fields {
                        let at = path.then(PathSeg::Field(field.name.clone()));
                        check_type(ws, &field.ty, &scope, &at, diags);
                    }
                }
                TypeDef::Enum(d) => {
                    for variant in &d.variants {
                        let at = path.then(PathSeg::Variant(variant.name.clone()));
                        check_type(ws, &variant.payload, &scope, &at, diags);
                    }
                }
                TypeDef::Alias(d) => check_type(ws, &d.target, &scope, &path, diags),
            }
        }

        for sig in &universe.functions {
            let path = at.then(PathSeg::Sig(sig.name.clone()));
            let scope = scope_of(&sig.params_decl);
            check_bounds(ws, &sig.params_decl, &path, diags);
            for (i, param) in sig.params.iter().enumerate() {
                check_type(ws, &param.ty, &scope, &path.then(PathSeg::Param(i)), diags);
            }
            check_type(ws, &sig.ret, &scope, &path.then(PathSeg::Ret), diags);
            for (i, effect) in sig.effects.iter().flatten().enumerate() {
                check_ref(ws, effect, &path.then(PathSeg::Effect(i)), diags);
            }
        }

        let _ = ui;
    }

    check_alias_cycles(ws, diags);
}

/// A generic parameter may only be bounded by interfaces.
fn check_bounds(
    ws: &CheckedWorkspace,
    params: &[TypeParamDecl],
    path: &TypePath,
    diags: &mut Diagnostics,
) {
    for (i, param) in params.iter().enumerate() {
        if param.arity > 1 {
            diags.error(
                CheckErrorKind::KindMismatch(format!(
                    "`{}` takes {} arguments, and only one-argument type constructors are supported",
                    param.name, param.arity
                )),
                path.then(PathSeg::Param(i)),
            );
        }
        if param.is_higher_order() && !param.bounds.is_empty() {
            diags.error(
                CheckErrorKind::BadBounds(format!(
                    "`{}` stands for a type constructor, and a type constructor cannot be bounded by an interface yet",
                    param.name
                )),
                path.then(PathSeg::Bound(i)),
            );
        }
        for bound in &param.bounds {
            let at = path.then(PathSeg::Bound(i));
            let Some(ix) = check_ref(ws, bound, &at, diags) else {
                continue;
            };
            let def = ws.def_at(ix);
            if def.as_interface().is_none() {
                diags.error(
                    CheckErrorKind::NotAnInterface {
                        name: ws.def_name(ix).clone(),
                        article: CheckErrorKind::article_for(def.kind_name()),
                        kind: def.kind_name(),
                    },
                    at,
                );
            }
        }
    }
}

fn check_unique_fields<'a>(
    names: impl Iterator<Item = &'a Ident>,
    path: &TypePath,
    diags: &mut Diagnostics,
) {
    let mut seen = HashSet::new();
    for name in names {
        if !seen.insert(name) {
            diags.error(
                CheckErrorKind::DuplicateField(name.clone()),
                path.then(PathSeg::Field(name.clone())),
            );
        }
    }
}

/// Resolves one reference, reporting whatever is wrong with it.
fn check_ref(
    ws: &CheckedWorkspace,
    r: &TypeRef,
    path: &TypePath,
    diags: &mut Diagnostics,
) -> Option<DefIx> {
    let Some(target) = ws.ref_target(r) else {
        // Normalization qualifies every reference, so this cannot happen for a
        // workspace that came through the front door.
        return None;
    };

    if ws.workspace().universe(&target.universe).is_none() {
        diags.error(
            CheckErrorKind::UnknownUniverse(target.universe.clone()),
            path.clone(),
        );
        return None;
    }

    let Some(ix) = ws.resolve(&target) else {
        diags.error(CheckErrorKind::UnknownType(target), path.clone());
        return None;
    };

    let expected = ws.def_at(ix).params().len();
    if r.args.len() != expected {
        diags.error(
            CheckErrorKind::ArityMismatch {
                name: target,
                expected,
                got: r.args.len(),
            },
            path.clone(),
        );
    }
    Some(ix)
}

/// Checks one argument of a reference against the parameter it is passed for.
///
/// A higher-order parameter takes a type constructor, whether written out or
/// passed on as a higher-order parameter of the caller. Anything else is a type.
/// A mismatch is reported here, where the argument is written, so the kind
/// error names the argument rather than the declaration.
fn check_ref_arg(
    ws: &CheckedWorkspace,
    arg: &Type,
    i: usize,
    target: Option<DefIx>,
    scope: &Scope,
    path: &TypePath,
    diags: &mut Diagnostics,
) {
    let wanted = target
        .and_then(|ix| ws.def_at(ix).params().get(i))
        .map(|p| p.arity);
    let as_constructor = match arg {
        Type::Constructor { .. } => true,
        Type::Param { name } => scope.get(name) == Some(&1),
        _ => false,
    };
    match (wanted, as_constructor) {
        (Some(0), true) => diags.error(
            CheckErrorKind::KindMismatch(
                "a type constructor was given for a parameter that takes a type".into(),
            ),
            path.clone(),
        ),
        (Some(1), false) => {
            diags.error(
                CheckErrorKind::KindMismatch(
                    "a parameter that stands for a type constructor was given a type".into(),
                ),
                path.clone(),
            );
            check_type(ws, arg, scope, path, diags);
        }
        // A constructor for a higher-order parameter is fine, and so is one the
        // caller holds itself; nothing else is checked here.
        (_, true) => {}
        (_, false) => check_type(ws, arg, scope, path, diags),
    }
}

/// The written name of a constructor.
fn constructor_name(functor: crate::ir::Functor) -> &'static str {
    match functor {
        crate::ir::Functor::List => "list",
        crate::ir::Functor::Optional => "optional",
        crate::ir::Functor::Future => "future",
    }
}

/// Walks a type, checking every reference, parameter use, and map key in it.
fn check_type(
    ws: &CheckedWorkspace,
    t: &Type,
    scope: &Scope,
    path: &TypePath,
    diags: &mut Diagnostics,
) {
    match t {
        Type::Ref(r) => {
            let target = check_ref(ws, r, path, diags);
            for (i, arg) in r.args.iter().enumerate() {
                check_ref_arg(ws, arg, i, target, scope, &path.then(PathSeg::Arg(i)), diags);
            }
        }
        Type::Param { name } => match scope.get(name) {
            None => diags.error(CheckErrorKind::UnboundParam(name.clone()), path.clone()),
            Some(arity) if *arity > 0 => diags.error(
                CheckErrorKind::UnappliedConstructor(name.clone()),
                path.clone(),
            ),
            Some(_) => {}
        },
        Type::Apply { name, args } => {
            match scope.get(name) {
                None => diags.error(CheckErrorKind::UnboundParam(name.clone()), path.clone()),
                Some(0) => diags.error(CheckErrorKind::AppliedType(name.clone()), path.clone()),
                Some(_) if args.len() != 1 => diags.error(
                    CheckErrorKind::ConstructorArity {
                        name: name.clone(),
                        got: args.len(),
                    },
                    path.clone(),
                ),
                Some(_) => {}
            }
            for (i, arg) in args.iter().enumerate() {
                check_type(ws, arg, scope, &path.then(PathSeg::Arg(i)), diags);
            }
        }
        Type::Constructor { functor } => diags.error(
            CheckErrorKind::KindMismatch(format!(
                "`{}` is a type constructor, not a type: it can only be passed for a higher-order parameter",
                constructor_name(*functor)
            )),
            path.clone(),
        ),
        Type::Map { key, value } => {
            if !key.is_valid_map_key() {
                diags.error(
                    CheckErrorKind::BadMapKey(describe(key)),
                    path.then(PathSeg::Key),
                );
            }
            check_type(ws, key, scope, &path.then(PathSeg::Key), diags);
            check_type(ws, value, scope, &path.then(PathSeg::Elem), diags);
        }
        Type::Optional { of } | Type::List { of } | Type::Future { of } => {
            check_type(ws, of, scope, &path.then(PathSeg::Elem), diags);
        }
        Type::Record { fields } => {
            check_unique_fields(fields.iter().map(|f| &f.name), path, diags);
            for field in fields {
                let at = path.then(PathSeg::Field(field.name.clone()));
                check_type(ws, &field.ty, scope, &at, diags);
            }
        }
        Type::Tuple { items } | Type::Union { members: items } => {
            for (i, item) in items.iter().enumerate() {
                check_type(ws, item, scope, &path.then(PathSeg::Member(i)), diags);
            }
        }
        Type::Function { params, ret } => {
            for (i, param) in params.iter().enumerate() {
                check_type(ws, param, scope, &path.then(PathSeg::Param(i)), diags);
            }
            check_type(ws, ret, scope, &path.then(PathSeg::Ret), diags);
        }
        Type::Bounded { of, .. } => {
            check_bounded(t, path, diags);
            check_type(ws, of, scope, &path.then(PathSeg::Elem), diags);
        }
        leaf => debug_assert!(leaf.is_leaf(), "unhandled type node {}", leaf.kind_name()),
    }
}

/// Bounds go on the kinds of type that have something to bound, and only the
/// restrictions that kind has: an integer's value; the length of a list, a map,
/// or bytes; a string's length in scalar values, its size in bytes, and the
/// pattern its text must match; a future's window. A count or a window cannot
/// go below zero, a range whose ends are the wrong way round admits nothing,
/// and a pattern must be a regular expression. Only a string says what it is
/// written in, in one language or the other kind of language but not both: a
/// human language by a well-formed BCP 47 tag, a programming language by a
/// name such as `python`.
fn check_bounded(node: &Type, path: &TypePath, diags: &mut Diagnostics) {
    let Type::Bounded {
        of,
        value,
        len,
        size,
        pattern,
        lang,
        code,
        valid,
        wait,
    } = node
    else {
        return;
    };
    let mut bad = |what: String| diags.error(CheckErrorKind::BadBounds(what), path.clone());
    let (takes_value, takes_len, takes_size, takes_pattern, takes_wait) = match of.as_ref() {
        Type::I32 | Type::I64 => (true, false, false, false, false),
        Type::List { .. } | Type::Map { .. } | Type::Bytes => (false, true, false, false, false),
        Type::String => (false, true, true, true, false),
        Type::Future { .. } => (false, false, false, false, true),
        Type::Bounded { .. } => {
            bad("bounds are given once".into());
            return;
        }
        other => {
            bad(format!(
                "`{}` takes no bounds; only an integer, a string, bytes, a list, a map, or a future does",
                describe(other)
            ));
            return;
        }
    };
    for (slot, bounds, allowed, counts) in [
        ("value", value, takes_value, false),
        ("len", len, takes_len, true),
        ("size", size, takes_size, true),
        ("wait", wait, takes_wait, true),
    ] {
        let Some(bounds) = bounds else {
            continue;
        };
        if !allowed {
            bad(format!("`{}` has no `{slot}` to bound", describe(of)));
            continue;
        }
        let ends = || [bounds.min, bounds.max].into_iter().flatten();
        if bounds.is_empty() {
            bad(format!("`{slot}` bounds of {bounds} admit nothing"));
        }
        if counts && ends().any(|n| n < 0) {
            bad(format!(
                "`{slot}` bounds of {bounds} go below zero, which a count or a window cannot"
            ));
        }
        if matches!(of.as_ref(), Type::I32) && ends().any(|n| i32::try_from(n).is_err()) {
            bad(format!(
                "`value` bounds of {bounds} reach outside a 32-bit integer"
            ));
        }
    }
    if let Some(pattern) = pattern {
        if !takes_pattern {
            bad(format!("`{}` has no `match` to bound", describe(of)));
        } else if let Err(e) = crate::ir::restrict::full_match(pattern, "") {
            bad(format!(
                "`match` pattern {pattern:?} is not a regular expression: {e}"
            ));
        }
    }
    let is_string = matches!(of.as_ref(), Type::String);
    if let Some(lang) = lang {
        if !is_string {
            bad(format!(
                "`{}` has no `lang`; only a string is written in a language",
                describe(of)
            ));
        } else if !crate::ir::restrict::is_lang_tag(lang) {
            bad(format!(
                "`lang` {lang:?} is not a BCP 47 language tag such as \"en\", \"es\" or \"pt-BR\""
            ));
        }
    }
    if let Some(code) = code {
        if !is_string {
            bad(format!(
                "`{}` has no `code`; only a string is written in a language",
                describe(of)
            ));
        } else if !crate::ir::restrict::is_code_name(code) {
            bad(format!(
                "`code` {code:?} is not a programming language name such as \"python\" or \"rust\""
            ));
        }
    }
    if *valid {
        match code {
            None => bad("`valid` says a string parses, and needs a `code` to say in what".into()),
            Some(name) if !crate::syntax::knows(name) => bad(format!(
                "`valid` needs a grammar for {name:?}, and this build has one for {}",
                crate::syntax::LANGUAGES.join(", ")
            )),
            Some(_) => {}
        }
    }
    if lang.is_some() && code.is_some() {
        bad(
            "a string is written in a human language (`lang`) or in code (`code`), not both".into(),
        );
    }
}

/// An alias that expands to itself has no meaning, and would hang anything that
/// tried to expand it.
fn check_alias_cycles(ws: &CheckedWorkspace, diags: &mut Diagnostics) {
    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        Open,
        Done,
    }

    let mut marks: Vec<Option<Mark>> = vec![None; ws.defs.len()];
    for start in 0..ws.defs.len() {
        if marks[start].is_some() {
            continue;
        }
        let mut stack = vec![DefIx(start)];
        walk_alias(ws, DefIx(start), &mut marks, &mut stack, diags);
    }

    /// Depth-first through alias targets, reporting the first loop found.
    fn walk_alias(
        ws: &CheckedWorkspace,
        ix: DefIx,
        marks: &mut Vec<Option<Mark>>,
        stack: &mut Vec<DefIx>,
        diags: &mut Diagnostics,
    ) {
        marks[ix.0] = Some(Mark::Open);
        let TypeDef::Alias(alias) = ws.def_at(ix) else {
            marks[ix.0] = Some(Mark::Done);
            return;
        };

        for next in alias_targets(ws, &alias.target) {
            match marks[next.0] {
                Some(Mark::Open) => {
                    let start = stack.iter().position(|s| *s == next).unwrap_or(0);
                    let mut trail: Vec<String> = stack[start..]
                        .iter()
                        .map(|s| ws.def_name(*s).to_string())
                        .collect();
                    trail.push(ws.def_name(next).to_string());
                    diags.error(
                        CheckErrorKind::AliasCycle(trail),
                        TypePath::root()
                            .then(PathSeg::Universe(ws.def_name(ix).universe.clone()))
                            .then(PathSeg::Def(ws.def_name(ix).name.clone())),
                    );
                }
                Some(Mark::Done) => {}
                None => {
                    stack.push(next);
                    walk_alias(ws, next, marks, stack, diags);
                    stack.pop();
                }
            }
        }
        marks[ix.0] = Some(Mark::Done);
    }

    /// Every declaration this type mentions, at any depth.
    ///
    /// An alias is only a name, so it has nothing for recursion to anchor on:
    /// there is no finite way to say what `alias A = [A]` stands for. Recursive
    /// types are declared as structs, which do have a name to refer back to.
    fn alias_targets(ws: &CheckedWorkspace, t: &Type) -> Vec<DefIx> {
        let mut out = Vec::new();
        if let Type::Ref(r) = t {
            out.extend(ws.ref_target(r).and_then(|q| ws.resolve(&q)));
        }
        for child in t.children() {
            out.extend(alias_targets(ws, child));
        }
        out
    }
}

#[cfg(test)]
mod tests {

    use crate::Workspace;
    use crate::check::check_workspace;

    fn errors(json: &str) -> Vec<String> {
        check_workspace(Workspace::from_json(json).expect("reads"))
            .err()
            .map(|d| d.errors.iter().map(ToString::to_string).collect())
            .unwrap_or_default()
    }

    #[test]
    fn a_language_goes_only_on_a_string_and_must_be_well_named() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[
                    {"name":"a","ty":{"k":"bounded","of":"i32","lang":"es"}},
                    {"name":"b","ty":{"k":"bounded","of":"str","lang":"Spanish language"}},
                    {"name":"c","ty":{"k":"bounded","of":"str","code":"py/thon"}},
                    {"name":"d","ty":{"k":"bounded","of":"str","lang":"es","code":"python"}},
                    {"name":"e","ty":{"k":"bounded","of":"bytes","code":"rust"}}]}]}]}"#,
        );
        let said = msgs.join("\n");
        for why in [
            "has no `lang`",
            "not a BCP 47 language tag",
            "not a programming language name",
            "not both",
            "has no `code`",
        ] {
            assert!(said.contains(why), "{why}:\n{said}");
        }

        let fine = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[
                    {"name":"note","ty":"str[lang es-MX]"},
                    {"name":"body","ty":"str[len 1.., code \"c++\"]"}]}]}]}"#,
        );
        assert!(fine.is_empty(), "{fine:?}");
    }

    #[test]
    fn a_pattern_and_a_window_are_checked_where_they_belong() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[
                    {"name":"a","ty":{"k":"bounded","of":"str","match":"("}},
                    {"name":"b","ty":{"k":"bounded","of":"i32","match":"[a-z]+"}},
                    {"name":"c","ty":{"k":"bounded","of":"i32","wait":{"max":5}}},
                    {"name":"d","ty":{"k":"bounded","of":{"k":"future","of":"str"},
                        "wait":{"min":5000,"max":100}}},
                    {"name":"e","ty":{"k":"bounded","of":{"k":"future","of":"str"},
                        "wait":{"min":-1}}}]}]}]}"#,
        );
        let said = msgs.join("\n");
        for why in [
            "not a regular expression",
            "has no `match` to bound",
            "has no `wait` to bound",
            "admit nothing",
            "below zero",
        ] {
            assert!(said.contains(why), "{why}:\n{said}");
        }

        let fine = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[
                    {"name":"word","ty":{"k":"bounded","of":"str","match":"[a-z]+"}},
                    {"name":"soon","ty":{"k":"bounded","of":{"k":"future","of":"str"},
                        "wait":{"min":100,"max":5000}}}]}]}]}"#,
        );
        assert!(fine.is_empty(), "{fine:?}");
    }

    #[test]
    fn bounds_go_only_where_something_can_be_bounded() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[
                    {"name":"a","ty":{"k":"bounded","of":"i32","len":{"max":4}}},
                    {"name":"b","ty":"[i64; -1]"},
                    {"name":"c","ty":"i32[5..1]"},
                    {"name":"d","ty":"i32[0..5000000000]"},
                    {"name":"e","ty":{"k":"bounded","of":"S","value":{"min":0}}},
                    {"name":"f","ty":{"k":"bounded","value":{"max":3},
                        "of":{"k":"bounded","of":"i32","value":{"min":0}}}}]}]}]}"#,
        );
        let said = msgs.join("\n");
        for why in [
            "has no `len` to bound",
            "below zero",
            "admit nothing",
            "outside a 32-bit integer",
            "takes no bounds",
            "given once",
        ] {
            assert!(said.contains(why), "{why}:\n{said}");
        }

        let fine = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Addr","fields":[
                    {"name":"octets","ty":"[i32[0..255]; 4]"},
                    {"name":"host","ty":"str[len 1..253, size ..253]"},
                    {"name":"tags","ty":"map<str, i64>[..10]"}]}]}]}"#,
        );
        assert!(fine.is_empty(), "{fine:?}");
    }

    #[test]
    fn a_reference_to_something_that_does_not_exist_is_reported() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[{"name":"f","ty":"Missing"}]}]}]}"#,
        );
        assert_eq!(msgs.len(), 1);
        assert!(msgs[0].contains("unknown type `demo::Missing`"), "{msgs:?}");
        assert!(msgs[0].starts_with("demo::S.f:"), "{msgs:?}");
    }

    #[test]
    fn a_reference_into_a_universe_that_is_not_loaded_is_reported() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[{"name":"f","ty":"other::T"}]}]}]}"#,
        );
        assert!(msgs[0].contains("unknown universe `other`"), "{msgs:?}");
    }

    #[test]
    fn a_reference_across_universes_is_fine_when_it_is_spelled_out() {
        let ws = check_workspace(
            Workspace::from_json(
                r#"{"universes":[
                    {"name":"geo","types":[{"k":"struct","name":"Point","fields":[]}]},
                    {"name":"app","types":[{"k":"struct","name":"Pin",
                        "fields":[{"name":"at","ty":"geo::Point"}]}]}]}"#,
            )
            .expect("reads"),
        );
        assert!(ws.is_ok(), "{:?}", ws.err());
    }

    #[test]
    fn the_wrong_number_of_type_arguments_is_reported() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Box","params":[{"name":"T"}],
                 "fields":[{"name":"item","ty":{"k":"param","name":"T"}}]},
                {"k":"struct","name":"S","fields":[{"name":"b","ty":"Box"}]}]}]}"#,
        );
        assert!(
            msgs[0].contains("takes 1 type argument(s), but 0 were given"),
            "{msgs:?}"
        );
    }

    #[test]
    fn a_parameter_nothing_bound_is_reported() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[{"name":"f","ty":{"k":"param","name":"T"}}]}]}]}"#,
        );
        assert!(msgs[0].contains("not a generic parameter"), "{msgs:?}");
    }

    #[test]
    fn a_map_key_that_no_language_could_represent_is_reported() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[{"name":"m",
                 "ty":{"k":"map","key":{"k":"f64"},"value":"str"}}]}]}]}"#,
        );
        assert!(msgs[0].contains("cannot be a map key"), "{msgs:?}");
        assert!(msgs[0].contains("demo::S.m.key"), "{msgs:?}");
    }

    #[test]
    fn an_alias_that_expands_to_itself_is_reported_rather_than_hanging() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"alias","name":"A","target":"B"},
                {"k":"alias","name":"B","target":"A"}]}]}"#,
        );
        assert!(msgs.iter().any(|m| m.contains("alias cycle")), "{msgs:?}");
    }

    #[test]
    fn an_alias_cannot_be_recursive_even_through_a_constructor() {
        // There is no finite way to say what this stands for, and an alias has
        // no name of its own to refer back to. Recursive types are structs.
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"alias","name":"Tree","target":"[Tree]"}]}]}"#,
        );
        assert!(msgs.iter().any(|m| m.contains("alias cycle")), "{msgs:?}");
    }

    #[test]
    fn a_struct_may_be_recursive_because_it_has_a_name_to_refer_back_to() {
        let ws = check_workspace(
            Workspace::from_json(
                r#"{"universes":[{"name":"demo","types":[
                    {"k":"struct","name":"Tree","fields":[
                        {"name":"value","ty":"i64"},{"name":"kids","ty":"[Tree]"}]}]}]}"#,
            )
            .expect("reads"),
        );
        assert!(ws.is_ok(), "{:?}", ws.err());
    }

    #[test]
    fn a_field_declared_twice_is_reported() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"S","fields":[
                    {"name":"f","ty":"i64"},{"name":"f","ty":"str"}]}]}]}"#,
        );
        assert!(msgs[0].contains("declared more than once"), "{msgs:?}");
    }

    #[test]
    fn a_generic_bounded_by_something_that_is_not_an_interface_is_reported() {
        let msgs = errors(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Thing","fields":[]},
                {"k":"struct","name":"Box","params":[{"name":"T","bounds":["Thing"]}],
                 "fields":[{"name":"item","ty":{"k":"param","name":"T"}}]}]}]}"#,
        );
        assert!(msgs[0].contains("not an interface"), "{msgs:?}");
    }
}
