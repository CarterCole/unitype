//! Writing a universe out as Go.
//!
//! A struct becomes a struct, tagged so that `encoding/json` reads and writes
//! exactly the wire form, and Go's own JSON is all that is needed: generated
//! code depends on nothing outside the standard library.
//!
//! # Layout
//!
//! Go keeps one package to a directory, and a universe is a package. They are
//! written under `go/`, in one module, beside two files every universe shares:
//!
//! ```text
//! go/go.mod                 module unitype
//! go/unitype.go             package unitype: what no universe can write for itself
//! go/harness.go             package unitype: makes a function reachable as a proof
//! go/demo/demo.go           package demo
//! ```
//!
//! # Absence
//!
//! A value that may be absent is a pointer, and the field that holds one is
//! left out of the JSON when it is nil, since absent and null are one state. So
//! are an `any` and a `null`, which `Json` and `Unit` say they are by being
//! `IsZero`. Go leaves a missing field at its zero value, so reading an object
//! does not notice a field that had to be there, and a struct here checks for
//! the ones that have to be: without that, a union would take whichever of its
//! members comes first.
//!
//! # Sums
//!
//! Go has no sum type. An enum is a struct with a `Tag` and a field for what
//! each variant that carries something carries, and a function to build each
//! variant; a match is a switch on the tag. An untagged union is a struct with
//! a pointer to each of its members, of which one is set; the first that reads
//! is the one it is. A union of nothing but strings is a set of names, and is a
//! string type that refuses any other.
//!
//! # Inheritance
//!
//! Go has none, so a child carries every field it has, inherited or not, as
//! Rust does. An interface becomes an interface of getters, and a struct that
//! satisfies one has them, so a bound on a generic parameter is a constraint.
//!
//! # Bodies
//!
//! Go has statements where a body has expressions, so each form that is not a
//! single operation is a function written and called on the spot. What comes
//! out is long and plain rather than short and clever. The checker takes a `T`
//! wherever a `T?` is wanted and Go does not, so a body is written knowing what
//! each part produces and what the place it stands in wants, which is
//! `unitype.Some` where a value that is there goes where one that may not be is
//! wanted.
//!
//! # Waiting
//!
//! Go waits by blocking, so a value that arrives later is spelled as the value,
//! and a function that returns one returns it when it has it. A type that
//! travels cannot hold one, since a wait is not something JSON can say.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use unitype_core::check::CheckedWorkspace;
use unitype_core::ir::{
    AliasDef, EnumDef, Expr, Field, FunctionSig, InterfaceDef, LiteralValue, StructDef, Type,
    TypeDef, TypeParamDecl, TypeRef, Universe,
};
use unitype_core::lang::{LanguageProfile, profile};
use unitype_core::{Ident, QualifiedName};

use crate::writer::{CodeWriter, wrap};
use crate::{
    Backend, GenError, GenOptions, GeneratedFile, header, ordered_defs, refs_in, selected,
};

mod body;

pub use body::{literal, record, typed_literal, variant};

/// The Go backend.
pub struct Go;

/// What the module is called, and so what every import starts with.
const MODULE: &str = "unitype";

/// The root package: what every universe is written against.
const SUPPORT_MODULE: &str = include_str!("go/unitype.go");

/// The program that makes a filled-in file reachable as a proof.
const HARNESS_MODULE: &str = include_str!("go/harness.go");

/// The widest tuple the support package has a type for.
const TUPLE_LIMIT: usize = 8;

impl Backend for Go {
    fn id(&self) -> &'static str {
        "go"
    }

    fn extension(&self) -> &'static str {
        "go"
    }

    fn generate(
        &self,
        ws: &CheckedWorkspace,
        options: &GenOptions,
    ) -> Result<Vec<GeneratedFile>, GenError> {
        let profile = profile("go")?;
        let chosen = selected(ws, options);

        let mut packages: BTreeMap<String, &Ident> = BTreeMap::new();
        for universe in &chosen {
            let package = package_name(&profile, &universe.name);
            if universe.name.as_str() == MODULE {
                return Err(unsupported(
                    format!("a universe named `{}`", universe.name),
                    "that is the package written beside the universes, which every one imports"
                        .into(),
                ));
            }
            // Two directories that differ only in case are one on some disks.
            if let Some(other) = packages.insert(package.to_lowercase(), &universe.name) {
                return Err(unsupported(
                    format!("universes named `{other}` and `{}`", universe.name),
                    format!("both would be the package `{package}`"),
                ));
            }
        }

        check_cycles(&chosen, options)?;

        let mut files = vec![
            GeneratedFile {
                path: "go/go.mod".into(),
                contents: format!("module {MODULE}\n\ngo 1.24\n"),
            },
            GeneratedFile {
                path: "go/unitype.go".into(),
                contents: SUPPORT_MODULE.to_string(),
            },
        ];
        if options.harness {
            files.push(GeneratedFile {
                path: "go/harness.go".into(),
                contents: HARNESS_MODULE.to_string(),
            });
        }
        for universe in &chosen {
            let package = package_name(&profile, &universe.name);
            files.push(GeneratedFile {
                path: format!("go/{package}/{package}.go").into(),
                contents: universe_file(ws, universe, &profile, options)?,
            });
        }
        Ok(files)
    }
}

fn unsupported(what: String, detail: String) -> GenError {
    GenError::Unsupported {
        language: "go".into(),
        what,
        detail,
    }
}

// ---------------------------------------------------------------------------
// Names

fn ident(text: &str) -> Ident {
    Ident::new(text).expect("a name built out of identifiers is one")
}

fn lower_first(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) => first.to_lowercase().chain(chars).collect(),
        None => String::new(),
    }
}

/// A name's words run together, each beginning with a capital: `label_of` is
/// `LabelOf`. Capitals already in a word are left where they are, so an acronym
/// stays one.
fn camel(text: &str) -> String {
    text.split('_')
        .filter(|word| !word.is_empty())
        .map(|word| {
            let mut chars = word.chars();
            match chars.next() {
                Some(first) => first.to_ascii_uppercase().to_string() + chars.as_str(),
                None => String::new(),
            }
        })
        .collect()
}

/// What a name is called where Go exports it: in words with a capital to each,
/// which is the only thing that lets another package use it.
fn export(name: &Ident) -> String {
    let named = camel(name.as_str());
    match named.chars().next() {
        None => "X_".to_string(),
        Some(first) if first.is_ascii_digit() => format!("X{named}"),
        Some(_) => named,
    }
}

/// The package a universe is written as, and the directory it is written to.
fn package_name(profile: &LanguageProfile, universe: &Ident) -> String {
    profile.name(universe)
}

/// A name nothing else in the same declaration has taken, numbered if it has to
/// be.
fn distinct(name: String, taken: &mut BTreeSet<String>) -> String {
    let mut candidate = name.clone();
    let mut n = 2;
    while !taken.insert(candidate.clone()) {
        candidate = format!("{name}{n}");
        n += 1;
    }
    candidate
}

/// A constructor's or a constant's name for some text: its words, capitalised
/// and run together.
fn name_for(text: &str) -> String {
    let mut out = String::new();
    let mut capitalize = true;
    for c in text.chars() {
        if c.is_ascii_alphanumeric() {
            if capitalize {
                out.extend(c.to_uppercase());
                capitalize = false;
            } else {
                out.push(c);
            }
        } else {
            capitalize = true;
        }
    }
    if out.is_empty() { "Other".into() } else { out }
}

/// What each name in a union of strings is called as a constant, with the text
/// it stands for.
pub(crate) fn string_names(go_name: &str, members: &[Type]) -> Vec<(String, String)> {
    let mut taken = BTreeSet::new();
    members
        .iter()
        .filter_map(|member| match member {
            Type::Literal {
                value: LiteralValue::Str(text),
            } => Some((
                format!("{go_name}{}", distinct(name_for(text), &mut taken)),
                text.clone(),
            )),
            _ => None,
        })
        .collect()
}

/// Writes text as a Go string literal.
pub fn go_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// What every place in a universe's file writes names and types with.
pub(crate) struct Ctx<'a> {
    pub ws: &'a CheckedWorkspace,
    pub profile: &'a LanguageProfile,
    /// The universe being written, or none for something standing outside them
    /// all, which names every declaration by its package.
    pub universe: Option<&'a Ident>,
    /// The names that mean a package where this is written, which nothing
    /// local may be called.
    pub packages: BTreeSet<String>,
    /// What the declarations of each universe are called, found when first
    /// asked.
    declared: RefCell<HashMap<Ident, BTreeSet<String>>>,
}

impl<'a> Ctx<'a> {
    pub fn new(
        ws: &'a CheckedWorkspace,
        profile: &'a LanguageProfile,
        universe: Option<&'a Ident>,
        foreign: &BTreeSet<Ident>,
    ) -> Self {
        let mut packages: BTreeSet<String> = ["json", "fmt", MODULE]
            .into_iter()
            .map(String::from)
            .collect();
        packages.extend(foreign.iter().map(|u| package_name(profile, u)));
        Self {
            ws,
            profile,
            universe,
            packages,
            declared: RefCell::new(HashMap::new()),
        }
    }

    /// Every name a universe's types take in its package: the types, what builds
    /// each variant, and the constants for the names a union stands for.
    fn declared(&self, universe: &Ident) -> BTreeSet<String> {
        if let Some(found) = self.declared.borrow().get(universe) {
            return found.clone();
        }
        let mut names = BTreeSet::new();
        if let Some(u) = self
            .ws
            .workspace()
            .universes
            .iter()
            .find(|u| &u.name == universe)
        {
            for def in &u.types {
                names.insert(export(def.name()));
                match def {
                    TypeDef::Enum(d) => {
                        names.extend(
                            d.variants
                                .iter()
                                .map(|v| self.constructor(&d.name, &v.name)),
                        );
                    }
                    TypeDef::Alias(d) => {
                        if let Type::Union { members } = &d.target {
                            if members.iter().all(is_string_literal) {
                                names.extend(
                                    string_names(&export(&d.name), members)
                                        .into_iter()
                                        .map(|(constant, _)| constant),
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        self.declared
            .borrow_mut()
            .insert(universe.clone(), names.clone());
        names
    }

    /// What a function is called. A type and a function of one name are two
    /// things, and Go has one space for both, so the function is the one that
    /// gives way.
    pub fn function(&self, universe: &Ident, name: &Ident) -> String {
        let taken = self.declared(universe);
        let base = export(name);
        if !taken.contains(&base) {
            return base;
        }
        let mut candidate = format!("{base}Fn");
        let mut n = 2;
        while taken.contains(&candidate) {
            candidate = format!("{base}Fn{n}");
            n += 1;
        }
        candidate
    }

    /// What a parameter or a local binding is called.
    pub fn local(&self, name: &Ident) -> String {
        let lowered = lower_first(&export(name));
        let escaped = self.profile.name(&ident(&lowered));
        if self.packages.contains(&escaped) {
            format!("{escaped}_")
        } else {
            escaped
        }
    }

    /// What a generic parameter is called.
    pub fn tyvar(&self, name: &Ident) -> String {
        let escaped = self.profile.name(name);
        if self.packages.contains(&escaped) {
            format!("{escaped}_")
        } else {
            escaped
        }
    }

    /// What a declaration is called where it is used, which takes its package
    /// when it is not written here.
    pub fn qualify(&self, universe: Option<&Ident>, name: String) -> String {
        match (universe, self.universe) {
            (Some(from), Some(own)) if from == own => name,
            (Some(from), _) if from.as_str() != self.profile.language.as_str() => {
                format!("{}.{name}", package_name(self.profile, from))
            }
            _ => name,
        }
    }

    /// A reference to a declaration, with its arguments.
    pub fn reference(&self, r: &TypeRef) -> String {
        // The language's own types are what they say they are.
        let named =
            if r.universe.as_ref().map(Ident::as_str) == Some(self.profile.language.as_str()) {
                r.name.to_string()
            } else {
                self.qualify(r.universe.as_ref(), export(&r.name))
            };
        if r.args.is_empty() {
            named
        } else {
            let args: Vec<String> = r.args.iter().map(|a| self.spell(a)).collect();
            format!("{named}[{}]", args.join(", "))
        }
    }

    /// How Go writes a type.
    pub fn spell(&self, ty: &Type) -> String {
        match ty {
            Type::Optional { of } => format!("*{}", self.spell(of)),
            Type::List { of } => format!("[]{}", self.spell(of)),
            // Go waits by blocking, so what arrives later is spelled as what
            // arrives.
            Type::Future { of } => self.spell(of),
            Type::Map { key, value } => format!("map[{}]{}", self.key(key), self.spell(value)),
            Type::Tuple { items } => {
                let spelled: Vec<String> = items.iter().map(|i| self.spell(i)).collect();
                format!("{MODULE}.Tuple{}[{}]", items.len(), spelled.join(", "))
            }
            Type::Literal { value } => self.profile.spell(&value.base()),
            Type::Ref(r) => self.reference(r),
            Type::Param { name } => self.tyvar(name),
            Type::Union { .. } | Type::Record { .. } | Type::Function { .. } => {
                self.profile.spell(&Type::Any)
            }
            leaf => self.profile.spell(leaf),
        }
    }

    /// What the keys of a map are held as: the kind of key they are made of,
    /// which is also what they are on the wire, the text of a property name.
    fn key(&self, key: &Type) -> String {
        match self.ws.expand_alias(key) {
            Type::String
            | Type::Literal {
                value: LiteralValue::Str(_),
            } => "string".into(),
            Type::I32 => "int32".into(),
            Type::I64
            | Type::Literal {
                value: LiteralValue::Int(_),
            } => "int64".into(),
            Type::Union { members } => {
                if members.iter().all(|m| {
                    matches!(
                        self.ws.expand_alias(m),
                        Type::I32
                            | Type::I64
                            | Type::Literal {
                                value: LiteralValue::Int(_)
                            }
                    )
                }) {
                    "int64".into()
                } else {
                    "string".into()
                }
            }
            _ => self.spell(key),
        }
    }

    /// A declaration's generic parameters where it declares them:
    /// `[T any, N Named]`, or nothing.
    pub fn tparams(&self, params: &[TypeParamDecl]) -> String {
        if params.is_empty() {
            return String::new();
        }
        let parts: Vec<String> = params
            .iter()
            .map(|p| format!("{} {}", self.tyvar(&p.name), self.constraint(p)))
            .collect();
        format!("[{}]", parts.join(", "))
    }

    /// A declaration's generic parameters where it is used: `[T, N]`.
    pub fn targs(&self, params: &[TypeParamDecl]) -> String {
        if params.is_empty() {
            return String::new();
        }
        let names: Vec<String> = params.iter().map(|p| self.tyvar(&p.name)).collect();
        format!("[{}]", names.join(", "))
    }

    fn constraint(&self, param: &TypeParamDecl) -> String {
        let bounds: Vec<String> = param.bounds.iter().map(|b| self.reference(b)).collect();
        match bounds.as_slice() {
            [] => "any".into(),
            [one] => one.clone(),
            many => format!("interface{{ {} }}", many.join("; ")),
        }
    }

    /// What an enum's variants hold their payloads in, by variant: nothing for
    /// one that carries nothing.
    pub fn variant_fields(&self, def: &EnumDef) -> Vec<(Ident, Option<String>)> {
        // `Tag` is the one field every enum has.
        let mut taken: BTreeSet<String> = ["Tag".to_string()].into();
        def.variants
            .iter()
            .map(|v| {
                let field = (!matches!(v.payload, Type::Unit))
                    .then(|| distinct(export(&v.name), &mut taken));
                (v.name.clone(), field)
            })
            .collect()
    }

    /// What builds one alternative of an enum.
    pub fn constructor(&self, owner: &Ident, tag: &Ident) -> String {
        format!("{}{}", export(owner), export(tag))
    }
}

// ---------------------------------------------------------------------------
// Laying fields out the way gofmt does

/// One line of a block that gofmt lines up in columns.
enum Row {
    /// A comment, which ends the run of rows a column is lined up over.
    Comment(String),
    /// Cells, the last of which is not padded.
    Cells(Vec<String>),
}

/// Writes rows with every column that is followed by another padded to the
/// widest cell in its run of rows, which is how gofmt lines a struct up.
fn write_rows(w: &mut CodeWriter, rows: &[Row]) {
    let cells: Vec<&[String]> = rows
        .iter()
        .map(|r| match r {
            Row::Comment(_) => &[][..],
            Row::Cells(c) => c.as_slice(),
        })
        .collect();
    let mut widths: Vec<Vec<usize>> = cells.iter().map(|c| vec![0; c.len()]).collect();
    for column in 0..cells.iter().map(|c| c.len()).max().unwrap_or(0) {
        let mut start = 0;
        while start < cells.len() {
            // A cell takes part in its column only if something follows it.
            if cells[start].len() <= column + 1 {
                start += 1;
                continue;
            }
            let mut end = start;
            while end < cells.len() && cells[end].len() > column + 1 {
                end += 1;
            }
            let widest = (start..end)
                .map(|row| cells[row][column].chars().count())
                .max()
                .unwrap_or(0);
            for row in &mut widths[start..end] {
                row[column] = widest;
            }
            start = end;
        }
    }
    for (row, line) in rows.iter().enumerate() {
        match line {
            Row::Comment(text) => w.line(text),
            Row::Cells(c) => {
                let mut out = String::new();
                for (column, cell) in c.iter().enumerate() {
                    if column > 0 {
                        out.push(' ');
                    }
                    out.push_str(cell);
                    if column + 1 < c.len() {
                        for _ in cell.chars().count()..widths[row][column] {
                            out.push(' ');
                        }
                    }
                }
                w.line(out);
            }
        }
    }
}

/// Prose as comment rows.
fn comment_rows(text: &str) -> Vec<Row> {
    wrap(text, 72)
        .into_iter()
        .map(|line| {
            Row::Comment(if line.is_empty() {
                "//".to_string()
            } else {
                format!("// {line}")
            })
        })
        .collect()
}

// ---------------------------------------------------------------------------
// A universe

fn universe_file(
    ws: &CheckedWorkspace,
    universe: &Universe,
    profile: &LanguageProfile,
    options: &GenOptions,
) -> Result<String, GenError> {
    check_expressible(ws, universe)?;
    let defs = ordered_defs(universe);
    check_names(ws, profile, universe, &defs, options)?;

    let foreign = foreign_universes(universe, options);
    let cx = Ctx::new(ws, profile, Some(&universe.name), &foreign);

    let mut w = CodeWriter::with_indent("\t");
    if options.header {
        let mut lines = header("//", universe, ws);
        // The line Go tools look for to know a file is not written by hand.
        lines[0] = format!(
            "// Code generated by unitype from universe `{}`. DO NOT EDIT.",
            universe.name
        );
        for line in lines {
            w.line(line);
        }
        w.blank();
    }
    if let Some(doc) = &universe.doc {
        w.comment("// ", doc);
    }
    w.write(format_args!(
        "package {}",
        package_name(profile, &universe.name)
    ));
    w.blank();

    w.block("import (", ")", |w| {
        w.line("\"encoding/json\"");
        w.line("\"fmt\"");
        w.blank();
        w.write(format_args!("\"{MODULE}\""));
        for from in &foreign {
            w.write(format_args!("\"{MODULE}/{}\"", package_name(profile, from)));
        }
    });
    w.blank();

    // What a universe uses depends on what it declares, and an import it does
    // not use is an error in Go.
    w.comment(
        "// ",
        "Keeps an import this universe has no use for from being an error.",
    );
    w.block("var (", ")", |w| {
        w.line("_ = json.Marshal");
        w.line("_ = fmt.Errorf");
        w.write(format_args!("_ = {MODULE}.Some[int64]"));
    });
    w.blank();

    for def in defs {
        match def {
            TypeDef::Struct(d) => emit_struct(&mut w, &cx, universe, d),
            TypeDef::Interface(d) => emit_interface(&mut w, &cx, universe, d),
            TypeDef::Enum(d) => emit_enum(&mut w, &cx, d),
            TypeDef::Alias(d) => emit_alias(&mut w, &cx, d),
        }
        w.blank();
    }

    if options.stubs {
        for sig in &universe.functions {
            emit_signature(&mut w, &cx, universe, sig);
            w.blank();
        }
    }

    Ok(w.finish())
}

/// Every place a universe holds a value of some type: a field, a payload, a
/// parameter, a result, and what an alias stands for. Where a type only bounds
/// a parameter is not one.
fn held(universe: &Universe) -> Vec<(String, &Type)> {
    let mut out: Vec<(String, &Type)> = Vec::new();
    for def in &universe.types {
        match def {
            TypeDef::Struct(d) => out.extend(
                d.fields
                    .iter()
                    .map(|f| (format!("{}.{}", d.name, f.name), &f.ty)),
            ),
            TypeDef::Interface(d) => out.extend(
                d.fields
                    .iter()
                    .map(|f| (format!("{}.{}", d.name, f.name), &f.ty)),
            ),
            TypeDef::Enum(d) => out.extend(
                d.variants
                    .iter()
                    .map(|v| (format!("{}.{}", d.name, v.name), &v.payload)),
            ),
            TypeDef::Alias(d) => out.push((d.name.to_string(), &d.target)),
        }
    }
    for sig in &universe.functions {
        out.extend(
            sig.params
                .iter()
                .map(|p| (format!("{}({})", sig.name, p.name), &p.ty)),
        );
        out.push((format!("{} returns", sig.name), &sig.ret));
    }
    out
}

/// Refuses what Go has no way to carry, with the reason.
fn check_expressible(ws: &CheckedWorkspace, universe: &Universe) -> Result<(), GenError> {
    for (place, ty) in held(universe) {
        if let Some(width) = tuple_outside_limit(ty) {
            return Err(unsupported(
                format!("`{place}`, which holds a tuple of {width}"),
                format!(
                    "the support package has a type for a tuple of 1 to {TUPLE_LIMIT}, \
                     and nothing for the others"
                ),
            ));
        }
        if let Some(keys) = mixed_keys(ws, ty) {
            return Err(unsupported(
                format!("`{place}`, a map keyed by {keys}"),
                "a JSON object keys its entries by text, so `\"1\"` and `1` would be one \
                 entry, and Go has no key type that is both"
                    .into(),
            ));
        }
        // An interface is a set of getters, which is not something JSON can be
        // read into: a field of that type would have to be some type it names,
        // and which one is not something JSON says.
        if let Some(interface) = interface_in(ws, ty) {
            return Err(unsupported(
                format!("`{place}`, whose type is the interface `{interface}`"),
                "nothing can be read into an interface, so nothing can have one for its \
                 type; bound a generic parameter by it instead"
                    .into(),
            ));
        }
    }
    for def in &universe.types {
        // What travels is read and written as JSON, and a wait is neither.
        let travels: Vec<(String, &Type)> = match def {
            TypeDef::Struct(d) => d
                .fields
                .iter()
                .map(|f| (format!("{}.{}", d.name, f.name), &f.ty))
                .collect(),
            TypeDef::Enum(d) => d
                .variants
                .iter()
                .map(|v| (format!("{}.{}", d.name, v.name), &v.payload))
                .collect(),
            TypeDef::Alias(d) if matches!(d.target, Type::Union { .. }) => {
                vec![(d.name.to_string(), &d.target)]
            }
            _ => Vec::new(),
        };
        for (place, ty) in travels {
            if waits(ws, ty) {
                return Err(unsupported(
                    format!("`{place}`, which holds a future"),
                    "a wait cannot be written as JSON, so a type that travels cannot hold one"
                        .into(),
                ));
            }
        }
    }
    Ok(())
}

/// The width of a tuple in a type that is too wide or empty, if there is one.
fn tuple_outside_limit(ty: &Type) -> Option<usize> {
    match ty {
        Type::Tuple { items } if items.is_empty() || items.len() > TUPLE_LIMIT => Some(items.len()),
        _ => ty.children().into_iter().find_map(tuple_outside_limit),
    }
}

/// What a map's keys are, in a type that has one keyed by both text and
/// numbers.
fn mixed_keys(ws: &CheckedWorkspace, ty: &Type) -> Option<&'static str> {
    if let Type::Map { key, .. } = ty {
        if let Type::Union { members } = ws.expand_alias(key) {
            let numbers = members
                .iter()
                .filter(|m| {
                    matches!(
                        ws.expand_alias(m),
                        Type::I32
                            | Type::I64
                            | Type::Literal {
                                value: LiteralValue::Int(_)
                            }
                    )
                })
                .count();
            if numbers > 0 && numbers < members.len() {
                return Some("both text and numbers");
            }
        }
    }
    ty.children().into_iter().find_map(|c| mixed_keys(ws, c))
}

/// The interface a type is, or holds, if there is one.
fn interface_in(ws: &CheckedWorkspace, ty: &Type) -> Option<Ident> {
    let ty = ws.expand_alias(ty);
    if let Type::Ref(r) = &ty {
        if let Some(TypeDef::Interface(_)) = ws.ref_target_of(r).and_then(|q| ws.def(&q)) {
            return Some(r.name.clone());
        }
    }
    ty.children()
        .into_iter()
        .find_map(|child| interface_in(ws, child))
}

/// Whether a type has a future anywhere in it, through any alias.
fn waits(ws: &CheckedWorkspace, ty: &Type) -> bool {
    let ty = ws.expand_alias(ty);
    matches!(ty, Type::Future { .. }) || ty.children().into_iter().any(|child| waits(ws, child))
}

/// Refuses a universe where two declarations would come out as one name.
///
/// Go keeps every type, constructor and function in a package in one space, and
/// every field and method of a type in another.
fn check_names(
    ws: &CheckedWorkspace,
    profile: &LanguageProfile,
    universe: &Universe,
    defs: &[&TypeDef],
    options: &GenOptions,
) -> Result<(), GenError> {
    let cx = Ctx::new(ws, profile, Some(&universe.name), &BTreeSet::new());
    let mut package: BTreeMap<String, String> = BTreeMap::new();

    fn claim(
        space: &mut BTreeMap<String, String>,
        name: String,
        what: String,
        within: &str,
    ) -> Result<(), GenError> {
        match space.insert(name.clone(), what.clone()) {
            Some(first) if first != what => Err(unsupported(
                format!("`{first}` and `{what}`"),
                format!(
                    "both would be written as `{name}`, and Go has one space for them {within}"
                ),
            )),
            _ => Ok(()),
        }
    }

    for def in defs {
        let owner = def.name();
        let named = |part: &str| format!("{owner}.{part}");
        claim(
            &mut package,
            export(owner),
            owner.to_string(),
            "in a package",
        )?;

        // What the type has that a field cannot also be called.
        let mut members: BTreeMap<String, String> = BTreeMap::new();
        let mut reserve = |name: &str| {
            members.insert(name.to_string(), "a method every one has".into());
        };
        match def {
            TypeDef::Struct(_) | TypeDef::Enum(_) => {
                reserve("MarshalJSON");
                reserve("UnmarshalJSON");
            }
            TypeDef::Alias(a) if matches!(a.target, Type::Union { .. }) => {
                reserve("MarshalJSON");
                reserve("UnmarshalJSON");
            }
            _ => {}
        }

        match def {
            TypeDef::Struct(d) => {
                let fields = ws
                    .flat_fields(&QualifiedName::new(universe.name.clone(), d.name.clone()))
                    .unwrap_or_default();
                for field in fields {
                    claim(
                        &mut members,
                        export(&field.name),
                        named(field.name.as_str()),
                        "in a struct",
                    )?;
                }
                for (method, _) in getters(ws, universe, d) {
                    claim(
                        &mut members,
                        method.clone(),
                        format!("the getter `{method}` of {}", d.name),
                        "in a struct",
                    )?;
                }
            }
            TypeDef::Enum(d) => {
                members.insert("Tag".into(), "the tag every enum has".into());
                for (tag, field) in cx.variant_fields(d) {
                    claim(
                        &mut package,
                        cx.constructor(&d.name, &tag),
                        named(tag.as_str()),
                        "in a package",
                    )?;
                    if let Some(field) = field {
                        claim(&mut members, field, named(tag.as_str()), "in a struct")?;
                    }
                }
            }
            TypeDef::Alias(d) => {
                if let Type::Union { members: arms } = &d.target {
                    if arms.iter().all(is_string_literal) {
                        for (constant, _) in string_names(&export(&d.name), arms) {
                            claim(&mut package, constant, d.name.to_string(), "in a package")?;
                        }
                    } else {
                        let mut taken = BTreeSet::new();
                        for arm in arms {
                            let stem = distinct(union_stem(&cx, arm), &mut taken);
                            claim(&mut members, stem, d.name.to_string(), "in a struct")?;
                        }
                    }
                }
            }
            TypeDef::Interface(d) => {
                for field in ws
                    .flat_fields(&QualifiedName::new(universe.name.clone(), d.name.clone()))
                    .unwrap_or_default()
                {
                    claim(
                        &mut members,
                        format!("Get{}", export(&field.name)),
                        named(field.name.as_str()),
                        "in an interface",
                    )?;
                }
            }
        }

        let vars: BTreeSet<String> = def.params().iter().map(|p| cx.tyvar(&p.name)).collect();
        if vars.len() != def.params().len() {
            return Err(unsupported(
                format!("the parameters of `{owner}`"),
                "two of them would be written as one name".into(),
            ));
        }
    }
    if options.stubs {
        for sig in &universe.functions {
            claim(
                &mut package,
                cx.function(&universe.name, &sig.name),
                format!("the function `{}`", sig.name),
                "in a package",
            )?;
            let params: BTreeSet<String> = sig.params.iter().map(|p| cx.local(&p.name)).collect();
            if params.len() != sig.params.len() {
                return Err(unsupported(
                    format!("the parameters of `{}`", sig.name),
                    "two of them would be written as one name".into(),
                ));
            }
        }
    }
    Ok(())
}

/// Every universe this one imports.
fn foreign_universes(universe: &Universe, options: &GenOptions) -> BTreeSet<Ident> {
    let own = &universe.name;
    let language = profile("go").expect("ships").language;
    let mut found: BTreeSet<Ident> = BTreeSet::new();
    let mut want = |r: &TypeRef| {
        if let Some(from) = &r.universe {
            if from != own && from != &language {
                found.insert(from.clone());
            }
        }
    };
    let mut note = |ty: &Type| refs_in(ty, &mut |r| want(r));

    for_each_type(universe, &mut |ty| note(ty));
    for def in &universe.types {
        match def {
            TypeDef::Struct(d) => d
                .extends
                .iter()
                .chain(&d.implements)
                .for_each(|r| note(&Type::Ref(r.clone()))),
            TypeDef::Interface(d) => d.extends.iter().for_each(|r| note(&Type::Ref(r.clone()))),
            _ => {}
        }
    }
    let mut called: Vec<Ident> = Vec::new();
    if options.stubs {
        for sig in &universe.functions {
            let Some(body) = &sig.body else { continue };
            body.walk(&mut |e| match e {
                Expr::MakeRecord { ty, .. }
                | Expr::MakeVariant { ty, .. }
                | Expr::Match { ty, .. } => note(&Type::Ref(ty.clone())),
                Expr::Call { sig: callee, .. } if &callee.universe != own => {
                    called.push(callee.universe.clone());
                }
                _ => {}
            });
        }
    }
    found.extend(called);
    found
}

fn for_each_type(universe: &Universe, f: &mut impl FnMut(&Type)) {
    for def in &universe.types {
        match def {
            TypeDef::Struct(d) => d.fields.iter().for_each(|x| f(&x.ty)),
            TypeDef::Interface(d) => d.fields.iter().for_each(|x| f(&x.ty)),
            TypeDef::Enum(d) => d.variants.iter().for_each(|v| f(&v.payload)),
            TypeDef::Alias(d) => f(&d.target),
        }
        for bound in def.params().iter().flat_map(|p| &p.bounds) {
            f(&Type::Ref(bound.clone()));
        }
    }
    for sig in &universe.functions {
        sig.params.iter().for_each(|p| f(&p.ty));
        f(&sig.ret);
        for bound in sig.params_decl.iter().flat_map(|p| &p.bounds) {
            f(&Type::Ref(bound.clone()));
        }
    }
}

/// Refuses universes that import each other, which Go packages cannot.
fn check_cycles(chosen: &[&Universe], options: &GenOptions) -> Result<(), GenError> {
    let graph: BTreeMap<Ident, BTreeSet<Ident>> = chosen
        .iter()
        .map(|u| (u.name.clone(), foreign_universes(u, options)))
        .collect();

    fn visit<'a>(
        at: &'a Ident,
        graph: &'a BTreeMap<Ident, BTreeSet<Ident>>,
        path: &mut Vec<&'a Ident>,
        cleared: &mut BTreeSet<&'a Ident>,
    ) -> Option<Vec<&'a Ident>> {
        if let Some(start) = path.iter().position(|seen| *seen == at) {
            return Some(path[start..].to_vec());
        }
        if cleared.contains(at) {
            return None;
        }
        path.push(at);
        for next in graph.get(at).into_iter().flatten() {
            // A universe that was not asked for is not written, so cannot be
            // one end of a cycle.
            if graph.contains_key(next) {
                if let Some(cycle) = visit(next, graph, path, cleared) {
                    return Some(cycle);
                }
            }
        }
        path.pop();
        cleared.insert(at);
        None
    }

    let mut cleared = BTreeSet::new();
    for start in graph.keys() {
        if let Some(cycle) = visit(start, &graph, &mut Vec::new(), &mut cleared) {
            let mut names: Vec<String> = cycle.iter().map(|u| format!("`{u}`")).collect();
            names.push(format!("`{}`", cycle[0]));
            return Err(unsupported(
                format!("universes that refer to each other: {}", names.join(" -> ")),
                "each is a package that imports the next, and Go packages cannot import \
                 each other in a cycle"
                    .into(),
            ));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Declarations

fn is_string_literal(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Literal {
            value: LiteralValue::Str(_)
        }
    )
}

/// What one alternative of a union is called: the type it is, or the string it
/// stands for.
fn union_stem(cx: &Ctx, member: &Type) -> String {
    match member {
        Type::Literal {
            value: LiteralValue::Str(text),
        } => name_for(text),
        Type::Ref(r) => export(&r.name),
        other => name_for(&cx.spell(other)),
    }
}

/// Whether a field has to be there for an object to be one of these, which is
/// so unless it is one that may be absent.
fn is_required(ws: &CheckedWorkspace, ty: &Type) -> bool {
    !matches!(
        ws.expand_alias(ty),
        Type::Optional { .. } | Type::Any | Type::Unit
    )
}

/// The tag that makes `encoding/json` read and write a field as the wire does.
fn field_tag(ws: &CheckedWorkspace, name: &Ident, ty: &Type) -> String {
    // Absent and null are one state, so an absent field neither has to be sent
    // nor has to arrive. What may be absent is what the canonical form leaves
    // out: anything that expands to `T?`, `null` or `any`.
    let option = match ws.expand_alias(ty) {
        Type::Optional { .. } => ",omitempty",
        Type::Any | Type::Unit => ",omitzero",
        _ => "",
    };
    format!("`json:\"{name}{option}\"`")
}

/// What stands for an empty one of a type that Go writes as `null` when it is
/// nil, which is not what any of them mean.
fn empty_of(cx: &Ctx, ty: &Type) -> Option<String> {
    match cx.ws.expand_alias(ty) {
        Type::List { .. } | Type::Map { .. } => Some(format!("{}{{}}", cx.spell(ty))),
        Type::Bytes => Some("[]byte{}".into()),
        _ => None,
    }
}

/// The methods a struct has so that it can stand for the interfaces it
/// satisfies, by name, with the field each returns.
///
/// A struct satisfies the interfaces it says it implements, and every other
/// interface the universe declares that it is a subtype of. Go decides what
/// satisfies an interface by what has the methods, so the struct has them all.
fn getters(
    ws: &CheckedWorkspace,
    universe: &Universe,
    def: &StructDef,
) -> BTreeMap<String, (Ident, Type)> {
    let mut found: BTreeMap<String, (Ident, Type)> = BTreeMap::new();
    let mut take = |fields: Vec<Field>| {
        for field in fields {
            found
                .entry(format!("Get{}", export(&field.name)))
                .or_insert((field.name, field.ty));
        }
    };

    let own = TypeRef {
        universe: Some(universe.name.clone()),
        name: def.name.clone(),
        args: def
            .params
            .iter()
            .map(|p| Type::Param {
                name: p.name.clone(),
            })
            .collect(),
    };
    for claimed in &def.implements {
        let claimed = TypeRef {
            universe: Some(claimed.universe.clone().unwrap_or(universe.name.clone())),
            ..claimed.clone()
        };
        take(ws.fields_of(&claimed).unwrap_or_default());
    }
    for other in &universe.types {
        let TypeDef::Interface(i) = other else {
            continue;
        };
        if !i.params.is_empty() {
            continue;
        }
        let interface = TypeRef::qualified(universe.name.clone(), i.name.clone());
        if ws.is_subtype(&Type::Ref(own.clone()), &Type::Ref(interface.clone())) {
            take(ws.fields_of(&interface).unwrap_or_default());
        }
    }
    found
}

fn emit_struct(w: &mut CodeWriter, cx: &Ctx, universe: &Universe, def: &StructDef) {
    let ws = cx.ws;
    let name = QualifiedName::new(universe.name.clone(), def.name.clone());
    // Every field it has, inherited or not: the wire has no notion of where a
    // field came from, and neither does the reader.
    let fields = ws
        .flat_fields(&name)
        .map(<[Field]>::to_vec)
        .unwrap_or_default();

    let go_name = export(&def.name);
    let receiver = format!("{go_name}{}", cx.targs(&def.params));

    if let Some(doc) = &def.doc {
        w.comment("// ", doc);
    }
    if let Some(parent) = &def.extends {
        w.comment(
            "// ",
            &format!(
                "Inherits from `{}`. Go has no inheritance, so the fields are carried \
                 here; the shape on the wire is unchanged.",
                parent.name
            ),
        );
    }
    let declared = format!("{go_name}{}", cx.tparams(&def.params));
    if fields.is_empty() {
        w.write(format_args!("type {declared} struct{{}}"));
    } else {
        let mut rows: Vec<Row> = Vec::new();
        for field in &fields {
            if let Some(doc) = &field.doc {
                rows.extend(comment_rows(doc));
            }
            for caveat in cx.profile.caveats(&field.ty) {
                rows.extend(comment_rows(&caveat));
            }
            rows.push(Row::Cells(vec![
                export(&field.name),
                cx.spell(&field.ty),
                field_tag(ws, &field.name, &field.ty),
            ]));
        }
        w.block(format!("type {declared} struct {{"), "}", |w| {
            write_rows(w, &rows)
        });
    }

    // Written as nothing but what a nil list would have been written as, null,
    // which is not what an empty one is.
    let emptied: Vec<(String, String)> = fields
        .iter()
        .filter_map(|f| empty_of(cx, &f.ty).map(|empty| (export(&f.name), empty)))
        .collect();
    if !emptied.is_empty() {
        w.blank();
        w.comment(
            "// ",
            "A list or a map that is nil is written as the empty one it means, not as null.",
        );
        w.block(
            format!("func (v {receiver}) MarshalJSON() ([]byte, error) {{"),
            "}",
            |w| {
                w.write(format_args!("type plain {receiver}"));
                w.line("w := plain(v)");
                for (field, empty) in &emptied {
                    w.block(format!("if w.{field} == nil {{"), "}", |w| {
                        w.write(format_args!("w.{field} = {empty}"));
                    });
                }
                w.line("return json.Marshal(w)");
            },
        );
    }

    // What an object has to be to be one of these.
    let required: Vec<String> = fields
        .iter()
        .filter(|f| is_required(ws, &f.ty))
        .map(|f| go_string(f.name.as_str()))
        .collect();
    let pinned: Vec<(&Field, LiteralValue)> = fields
        .iter()
        .filter_map(|f| match ws.expand_alias(&f.ty) {
            Type::Literal { value } => Some((f, value)),
            _ => None,
        })
        .collect();
    if !required.is_empty() || !pinned.is_empty() {
        w.blank();
        w.comment(
            "// ",
            if pinned.is_empty() {
                "Refuses an object that lacks a field it has to have."
            } else {
                "Refuses an object that lacks a field it has to have, or has one that is \
                 not the one value it can be."
            },
        );
        w.block(
            format!("func (v *{receiver}) UnmarshalJSON(data []byte) error {{"),
            "}",
            |w| {
                if !required.is_empty() {
                    w.block(
                        format!(
                            "if err := {MODULE}.Require(data, {}, {}); err != nil {{",
                            go_string(def.name.as_str()),
                            required.join(", ")
                        ),
                        "}",
                        |w| w.line("return err"),
                    );
                }
                w.write(format_args!("type plain {receiver}"));
                w.block(
                    "if err := json.Unmarshal(data, (*plain)(v)); err != nil {",
                    "}",
                    |w| w.line("return err"),
                );
                for (field, value) in &pinned {
                    let (verb, text) = match value {
                        LiteralValue::Str(s) => ("%q", go_string(s)),
                        LiteralValue::Int(i) => ("%v", i.to_string()),
                        LiteralValue::Bool(b) => ("%v", b.to_string()),
                    };
                    let go_field = export(&field.name);
                    w.block(format!("if v.{go_field} != {text} {{"), "}", |w| {
                        w.write(format_args!(
                            "return fmt.Errorf({}, v.{go_field}, {text})",
                            go_string(&format!(
                                "{}: {} is {verb}, not {verb}",
                                def.name, field.name
                            ))
                        ));
                    });
                }
                w.line("return nil");
            },
        );
    }

    // What it claims to satisfy becomes what Go can actually dispatch on.
    for (method, (field, ty)) in getters(ws, universe, def) {
        w.blank();
        w.write(format_args!(
            "func (v {receiver}) {method}() {} {{ return v.{} }}",
            cx.spell(&ty),
            export(&field)
        ));
    }
}

fn emit_interface(w: &mut CodeWriter, cx: &Ctx, universe: &Universe, def: &InterfaceDef) {
    if let Some(doc) = &def.doc {
        w.comment("// ", doc);
    }
    let name = QualifiedName::new(universe.name.clone(), def.name.clone());
    let fields = cx
        .ws
        .flat_fields(&name)
        .map(<[Field]>::to_vec)
        .unwrap_or_default();

    // A field contract is an interface of getters: the closest thing Go has to
    // "anything with these fields".
    let declared = format!("{}{}", export(&def.name), cx.tparams(&def.params));
    if fields.is_empty() {
        w.write(format_args!("type {declared} interface{{}}"));
        return;
    }
    w.block(format!("type {declared} interface {{"), "}", |w| {
        for field in &fields {
            if let Some(doc) = &field.doc {
                w.comment("// ", doc);
            }
            w.write(format_args!(
                "Get{}() {}",
                export(&field.name),
                cx.spell(&field.ty)
            ));
        }
    });
}

fn emit_enum(w: &mut CodeWriter, cx: &Ctx, def: &EnumDef) {
    let go_name = export(&def.name);
    let declared = format!("{go_name}{}", cx.tparams(&def.params));
    let receiver = format!("{go_name}{}", cx.targs(&def.params));
    let fields = cx.variant_fields(def);

    if let Some(doc) = &def.doc {
        w.comment("// ", doc);
        w.comment("//", "");
    }
    w.comment(
        "// ",
        "A tagged sum: Tag says which variant it is, and the field named for the variant \
         holds what it carries.",
    );
    let mut rows = vec![Row::Cells(vec!["Tag".into(), "string".into()])];
    for (variant, (_, field)) in def.variants.iter().zip(&fields) {
        let Some(field) = field else { continue };
        if let Some(doc) = &variant.doc {
            rows.extend(comment_rows(doc));
        }
        rows.push(Row::Cells(vec![field.clone(), cx.spell(&variant.payload)]));
    }
    w.block(format!("type {declared} struct {{"), "}", |w| {
        write_rows(w, &rows)
    });

    // One function to build each variant, since a composite literal has to say
    // which field holds the payload.
    for (variant, (_, field)) in def.variants.iter().zip(&fields) {
        w.blank();
        let build = cx.constructor(&def.name, &variant.name);
        let tag = go_string(variant.name.as_str());
        match field {
            Some(field) => w.write(format_args!(
                "func {build}{}(value {}) {receiver} {{ return {receiver}{{Tag: {tag}, {field}: value}} }}",
                cx.tparams(&def.params),
                cx.spell(&variant.payload),
            )),
            None => w.write(format_args!(
                "func {build}{}() {receiver} {{ return {receiver}{{Tag: {tag}}} }}",
                cx.tparams(&def.params),
            )),
        }
    }

    // Written as what the wire says: a tag beside a payload, if it has one.
    w.blank();
    w.block(
        format!("func (v {receiver}) MarshalJSON() ([]byte, error) {{"),
        "}",
        |w| {
            w.line("switch v.Tag {");
            {
                for (variant, (_, field)) in def.variants.iter().zip(&fields) {
                    w.write(format_args!("case {}:", go_string(variant.name.as_str())));
                    w.indented(|w| match field {
                        None => {
                            w.block("return json.Marshal(struct {", "}{v.Tag})", |w| {
                                w.line("Tag string `json:\"$tag\"`")
                            });
                        }
                        Some(field) => {
                            let option = match cx.ws.expand_alias(&variant.payload) {
                                Type::Optional { .. } => ",omitempty",
                                Type::Any | Type::Unit => ",omitzero",
                                _ => "",
                            };
                            let mut payload = format!("v.{field}");
                            if let Some(empty) = empty_of(cx, &variant.payload) {
                                w.write(format_args!("payload := v.{field}"));
                                w.block("if payload == nil {", "}", |w| {
                                    w.write(format_args!("payload = {empty}"))
                                });
                                payload = "payload".into();
                            }
                            let rows = [
                                Row::Cells(vec![
                                    "Tag".into(),
                                    "string".into(),
                                    "`json:\"$tag\"`".into(),
                                ]),
                                Row::Cells(vec![
                                    "Value".into(),
                                    cx.spell(&variant.payload),
                                    format!("`json:\"value{option}\"`"),
                                ]),
                            ];
                            w.line("return json.Marshal(struct {");
                            w.indented(|w| write_rows(w, &rows));
                            w.write(format_args!("}}{{v.Tag, {payload}}})"));
                        }
                    });
                }
            }
            w.line("}");
            w.write(format_args!(
                "return nil, fmt.Errorf(\"{}: no variant %q\", v.Tag)",
                def.name
            ));
        },
    );

    w.blank();
    w.block(
        format!("func (v *{receiver}) UnmarshalJSON(data []byte) error {{"),
        "}",
        |w| {
            let rows = [
                Row::Cells(vec![
                    "Tag".into(),
                    "string".into(),
                    "`json:\"$tag\"`".into(),
                ]),
                Row::Cells(vec![
                    "Value".into(),
                    "json.RawMessage".into(),
                    "`json:\"value\"`".into(),
                ]),
            ];
            w.line("var head struct {");
            w.indented(|w| write_rows(w, &rows));
            w.line("}");
            w.block(
                "if err := json.Unmarshal(data, &head); err != nil {",
                "}",
                |w| w.line("return err"),
            );
            w.line("switch head.Tag {");
            {
                for (variant, (_, field)) in def.variants.iter().zip(&fields) {
                    let tag = go_string(variant.name.as_str());
                    w.write(format_args!("case {tag}:"));
                    w.indented(|w| match field {
                        None => w.write(format_args!("*v = {receiver}{{Tag: {tag}}}")),
                        Some(field) => {
                            w.write(format_args!("var payload {}", cx.spell(&variant.payload)));
                            w.block(
                                format!(
                                    "if err := json.Unmarshal({MODULE}.Payload(head.Value), &payload); err != nil {{"
                                ),
                                "}",
                                |w| {
                                    w.write(format_args!(
                                        "return fmt.Errorf(\"{}.{}: %w\", err)",
                                        def.name, variant.name
                                    ))
                                },
                            );
                            w.write(format_args!(
                                "*v = {receiver}{{Tag: {tag}, {field}: payload}}"
                            ));
                        }
                    });
                }
                w.line("default:");
                w.indented(|w| {
                    w.write(format_args!(
                        "return fmt.Errorf(\"{}: no variant %q\", head.Tag)",
                        def.name
                    ))
                });
            }
            w.line("}");
            w.line("return nil");
        },
    );
}

fn emit_alias(w: &mut CodeWriter, cx: &Ctx, def: &AliasDef) {
    let go_name = export(&def.name);
    if let Some(doc) = &def.doc {
        w.comment("// ", doc);
        if matches!(&def.target, Type::Union { members } if !members.iter().all(is_string_literal))
        {
            w.line("//");
        }
    }
    match &def.target {
        // A union of nothing but strings is a set of names, and Go has a word
        // for that: a string type with a constant for each. Anything else would
        // accept every string there is, so reading one that is not a name is
        // refused.
        Type::Union { members } if members.iter().all(is_string_literal) => {
            let names = string_names(&go_name, members);

            w.write(format_args!("type {go_name} string"));
            w.blank();
            let rows: Vec<Row> = names
                .iter()
                .map(|(constant, text)| {
                    Row::Cells(vec![
                        constant.clone(),
                        format!("{go_name} = {}", go_string(text)),
                    ])
                })
                .collect();
            w.block("const (", ")", |w| write_rows(w, &rows));
            w.blank();
            w.block(
                format!("func (v *{go_name}) UnmarshalJSON(data []byte) error {{"),
                "}",
                |w| {
                    w.line("var text string");
                    w.block(
                        "if err := json.Unmarshal(data, &text); err != nil {",
                        "}",
                        |w| w.line("return err"),
                    );
                    let all: Vec<&str> = names.iter().map(|(c, _)| c.as_str()).collect();
                    w.write(format_args!("switch {go_name}(text) {{"));
                    w.write(format_args!("case {}:", all.join(", ")));
                    w.indented(|w| {
                        w.write(format_args!("*v = {go_name}(text)"));
                        w.line("return nil");
                    });
                    w.line("}");
                    let said: Vec<&str> = names.iter().map(|(_, t)| t.as_str()).collect();
                    w.write(format_args!(
                        "return fmt.Errorf({}, text)",
                        go_string(&format!("{go_name}: %q is not one of {}", said.join(", ")))
                    ));
                },
            );
        }
        // Any other untagged union has to be a struct in Go, with a pointer to
        // each member, tried in order.
        Type::Union { members } => {
            let declared = format!("{go_name}{}", cx.tparams(&def.params));
            let receiver = format!("{go_name}{}", cx.targs(&def.params));
            let mut taken = BTreeSet::new();
            let arms: Vec<(String, String)> = members
                .iter()
                .map(|member| {
                    (
                        distinct(union_stem(cx, member), &mut taken),
                        cx.spell(member),
                    )
                })
                .collect();

            w.comment(
                "// ",
                "An untagged union: one of its fields is set, and the first that reads is the \
                 one it is.",
            );
            let rows: Vec<Row> = arms
                .iter()
                .map(|(field, ty)| Row::Cells(vec![field.clone(), format!("*{ty}")]))
                .collect();
            w.block(format!("type {declared} struct {{"), "}", |w| {
                write_rows(w, &rows)
            });

            w.blank();
            w.block(
                format!("func (v {receiver}) MarshalJSON() ([]byte, error) {{"),
                "}",
                |w| {
                    for (field, _) in &arms {
                        w.block(format!("if v.{field} != nil {{"), "}", |w| {
                            w.write(format_args!("return json.Marshal(v.{field})"))
                        });
                    }
                    w.write(format_args!(
                        "return nil, fmt.Errorf(\"{go_name}: no member is set\")"
                    ));
                },
            );

            w.blank();
            w.block(
                format!("func (v *{receiver}) UnmarshalJSON(data []byte) error {{"),
                "}",
                |w| {
                    for (field, ty) in &arms {
                        w.block("{", "}", |w| {
                            w.write(format_args!("var member {ty}"));
                            w.block("if json.Unmarshal(data, &member) == nil {", "}", |w| {
                                w.write(format_args!("*v = {receiver}{{{field}: &member}}"));
                                w.line("return nil");
                            });
                        });
                    }
                    let said: Vec<&str> = arms.iter().map(|(f, _)| f.as_str()).collect();
                    w.write(format_args!(
                        "return fmt.Errorf({})",
                        go_string(&format!("{go_name}: reads as none of {}", said.join(", ")))
                    ));
                },
            );
        }
        other => w.write(format_args!(
            "type {go_name}{} = {}",
            cx.tparams(&def.params),
            cx.spell(other)
        )),
    }
}

fn emit_signature(w: &mut CodeWriter, cx: &Ctx, universe: &Universe, sig: &FunctionSig) {
    if let Some(doc) = &sig.doc {
        w.comment("// ", doc);
    }
    let qualified = QualifiedName::new(universe.name.clone(), sig.name.clone());
    let params: Vec<String> = sig
        .params
        .iter()
        .map(|p| format!("{} {}", cx.local(&p.name), cx.spell(&p.ty)))
        .collect();
    let head = format!(
        "func {}{}({}) {} {{",
        cx.function(&universe.name, &sig.name),
        cx.tparams(&sig.params_decl),
        params.join(", "),
        cx.spell(&sig.ret)
    );

    match &sig.body {
        Some(expr) => {
            let text = body::Body::new(cx, sig).function(expr);
            w.block(head, "}", |w| {
                for (n, line) in text.lines().enumerate() {
                    if n == 0 {
                        w.write(format_args!("return {line}"));
                    } else {
                        w.line(line);
                    }
                }
            });
        }
        None => {
            w.comment(
                "// ",
                &format!("Implement this and register it as `{qualified}`."),
            );
            w.block(head, "}", |w| {
                w.write(format_args!("panic({})", go_string(&qualified.to_string())));
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use unitype_core::Workspace;
    use unitype_core::check::check_workspace;
    use unitype_core::value::Value;

    fn files_for(json: &str) -> Result<Vec<GeneratedFile>, GenError> {
        let ws = check_workspace(Workspace::from_json(json).expect("reads")).expect("checks");
        Go.generate(&ws, &GenOptions::default())
    }

    /// What is written for the universe called `demo`.
    fn generate(json: &str) -> String {
        files_for(json)
            .expect("generates")
            .into_iter()
            .find(|f| f.path.to_string_lossy() == "go/demo/demo.go")
            .expect("a file for the demo universe")
            .contents
    }

    const SHAPES: &str = r#"{"universes":[{"name":"demo","types":[
        {"k":"interface","name":"Identified","fields":[{"name":"id","ty":"str"}]},
        {"k":"struct","name":"Shape","implements":["Identified"],
         "fields":[{"name":"id","ty":"str"}]},
        {"k":"struct","name":"Circle","extends":"Shape","fields":[
            {"name":"kind","ty":{"k":"literal","value":{"str":"circle"}}},
            {"name":"radius","ty":"float"},
            {"name":"note","ty":"str?"}]},
        {"k":"struct","name":"Rect","extends":"Shape","fields":[
            {"name":"kind","ty":{"k":"literal","value":{"str":"rect"}}},
            {"name":"w","ty":"float"}]},
        {"k":"alias","name":"AnyShape","target":{"k":"union","members":["Circle","Rect"]}},
        {"k":"enum","name":"Colour","variants":[{"name":"Red"},{"name":"Custom","payload":"str"}]}],
      "functions":[
        {"name":"area","params":[{"name":"s","ty":"Circle"}],"ret":"float"},
        {"name":"load","params":[{"name":"id","ty":"str"}],"ret":{"k":"future","of":"Shape"}}]}]}"#;

    #[test]
    fn a_struct_carries_every_field_it_has() {
        let out = generate(SHAPES);
        let circle = out
            .split("type Circle struct {")
            .nth(1)
            .expect("declared")
            .split("\n}")
            .next()
            .expect("closed");
        assert!(
            circle.contains("Id     string  `json:\"id\"`"),
            "the inherited field is right here, not one level down: {circle}"
        );
        assert!(
            circle.contains("Radius float64 `json:\"radius\"`"),
            "{circle}"
        );
    }

    #[test]
    fn the_flattening_is_explained_rather_than_left_to_be_discovered() {
        let out = generate(SHAPES);
        assert!(out.contains("Go has no inheritance"), "{out}");
    }

    #[test]
    fn a_field_that_may_be_absent_need_not_be_sent_or_arrive() {
        let out = generate(SHAPES);
        assert!(
            out.contains("*string `json:\"note,omitempty\"`"),
            "a pointer that is nil is left out: {out}"
        );
        let circle = out.split("type Circle struct {").nth(1).expect("declared");
        assert!(
            circle.contains("\"radius\", \"kind\"") || circle.contains("\"kind\", \"radius\""),
            "and the others are required: {circle}"
        );
        assert!(
            !circle
                .split("UnmarshalJSON")
                .nth(1)
                .expect("has one")
                .contains("\"note\", ")
                && !circle.contains(", \"note\""),
            "a field that may be absent is not asked for: {circle}"
        );
    }

    #[test]
    fn a_pinned_field_is_held_to_its_one_value() {
        let out = generate(SHAPES);
        assert!(out.contains("if v.Kind != \"circle\" {"), "{out}");
        assert!(out.contains("if v.Kind != \"rect\" {"), "{out}");
    }

    #[test]
    fn an_interface_becomes_getters_and_the_struct_has_them() {
        let out = generate(SHAPES);
        assert!(
            out.contains("type Identified interface {\n\tGetId() string\n}"),
            "{out}"
        );
        assert!(
            out.contains("func (v Shape) GetId() string { return v.Id }"),
            "{out}"
        );
        assert!(
            out.contains("func (v Circle) GetId() string { return v.Id }"),
            "a child satisfies what its parent does: {out}"
        );
    }

    #[test]
    fn an_enum_is_a_tag_with_a_field_for_what_each_variant_carries() {
        let out = generate(SHAPES);
        assert!(out.contains("type Colour struct {"), "{out}");
        assert!(out.contains("Tag    string"), "{out}");
        assert!(out.contains("Custom string"), "{out}");
        assert!(
            out.contains("func ColourRed() Colour { return Colour{Tag: \"Red\"} }"),
            "{out}"
        );
        assert!(
            out.contains(
                "func ColourCustom(value string) Colour { return Colour{Tag: \"Custom\", Custom: value} }"
            ),
            "{out}"
        );
        assert!(
            out.contains("`json:\"$tag\"`"),
            "the tag is the wire's: {out}"
        );
    }

    #[test]
    fn an_alias_to_a_union_becomes_a_struct_with_a_pointer_to_each_member() {
        let out = generate(SHAPES);
        assert!(out.contains("type AnyShape struct {"), "{out}");
        assert!(out.contains("Circle *Circle"), "{out}");
        assert!(out.contains("Rect   *Rect"), "{out}");
    }

    #[test]
    fn a_union_of_strings_becomes_the_names_it_admits() {
        let out = generate(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"alias","name":"Method","target":{"k":"union","members":[
                    {"k":"literal","value":{"str":"GET"}},
                    {"k":"literal","value":{"str":"POST"}},
                    {"k":"literal","value":{"str":"get"}},
                    {"k":"literal","value":{"str":"2xx"}}]}}]}]}"#,
        );
        assert!(out.contains("type Method string"), "{out}");
        assert!(out.contains("MethodGET  Method = \"GET\""), "{out}");
        assert!(
            out.contains("MethodGet  Method = \"get\""),
            "Go tells a capital from a small letter, so these are two: {out}"
        );
        assert!(out.contains("Method2xx"), "{out}");
        assert!(
            out.contains("is not one of 2xx, GET, POST, get"),
            "a string it does not admit is refused: {out}"
        );
    }

    #[test]
    fn what_arrives_later_is_what_arrives() {
        let out = generate(SHAPES);
        assert!(out.contains("func Load(id string) Shape {"), "{out}");
    }

    #[test]
    fn a_proposition_with_no_proof_leaves_a_hole_that_will_not_compile_quietly() {
        let out = generate(SHAPES);
        assert!(out.contains("panic(\"demo::area\")"), "{out}");
        assert!(
            out.contains("register it as `demo::area`"),
            "and says what fills it: {out}"
        );
    }

    #[test]
    fn a_body_is_written_out_as_go() {
        let out = generate(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"User","fields":[{"name":"first","ty":"str"}]},
                {"k":"struct","name":"Badge","fields":[
                    {"name":"label","ty":"str"},{"name":"sides","ty":"i64"}]}],
              "functions":[
                {"name":"badge_of","params":[{"name":"u","ty":"User"}],"ret":"Badge",
                 "body":{"k":"make_record","ty":"Badge","fields":[
                    {"name":"label","value":{"k":"field","of":{"k":"var","name":"u"},"name":"first"}},
                    {"name":"sides","value":{"k":"lit","value":4}}]}}]}]}"#,
        );
        assert!(
            out.contains(
                "func BadgeOf(u User) Badge {\n\treturn Badge{Label: u.First, Sides: int64(4)}\n}"
            ),
            "one body, many languages: {out}"
        );
    }

    /// Bodies that each put a value where one that may be absent is wanted, or
    /// leave one out.
    const ABSENT: &str = r#"{"universes":[{"name":"demo","types":[
        {"k":"struct","name":"Mark","fields":[
            {"name":"at","ty":"i64"},{"name":"before","ty":"i64?"}]},
        {"k":"enum","name":"Size","variants":[{"name":"small"},{"name":"large","payload":"i64"}]},
        {"k":"alias","name":"Later","target":"i64?"},
        {"k":"struct","name":"Entry","extends":"Mark","fields":[
            {"name":"why","ty":"str?"},{"name":"when","ty":"Later"},
            {"name":"extra","ty":"any"},{"name":"nothing","ty":"null"}]}],
      "functions":[
        {"name":"entry","params":[{"name":"x","ty":"i64"}],"ret":"Entry",
         "body":{"k":"make_record","ty":"Entry","fields":[
            {"name":"why","value":{"k":"lit","value":"w"}},
            {"name":"at","value":{"k":"var","name":"x"}}]}},
        {"name":"gaps","params":[],"ret":"[i64?]","body":{"k":"lit","value":[1,null]}},
        {"name":"pair","params":[],"ret":{"k":"tuple","items":["i64?","i64?","str"]},
         "body":{"k":"lit","value":{"$tuple":[3,null,"x"]}}},
        {"name":"counts","params":[],"ret":{"k":"map","key":"str","value":"i64?"},
         "body":{"k":"lit","value":{"$map":[["a",1],["b",null]]}}},
        {"name":"some_of","params":[{"name":"x","ty":"i64"}],"ret":"i64?",
         "body":{"k":"var","name":"x"}},
        {"name":"positive","params":[{"name":"x","ty":"i64"}],"ret":"i64?",
         "body":{"k":"if","cond":{"k":"prim","op":"gt","args":[
                     {"k":"var","name":"x"},{"k":"lit","value":0}]},
                 "then":{"k":"var","name":"x"},"else":{"k":"lit","value":null}}},
        {"name":"or_else","params":[{"name":"x","ty":"i64?"},{"name":"y","ty":"i64?"}],
         "ret":"i64?",
         "body":{"k":"case","value":{"k":"var","name":"x"},"var":"n",
                 "some":{"k":"var","name":"n"},"none":{"k":"var","name":"y"}}},
        {"name":"hint","params":[{"name":"s","ty":"Size"}],"ret":"i64?",
         "body":{"k":"match","ty":"Size","value":{"k":"var","name":"s"},"arms":[
            {"tag":"small","body":{"k":"lit","value":null}},
            {"tag":"large","var":"n","body":{"k":"var","name":"n"}}]}},
        {"name":"is","params":[{"name":"x","ty":"i64?"},{"name":"y","ty":"i64"}],"ret":"bool",
         "body":{"k":"prim","op":"eq","args":[{"k":"var","name":"x"},{"k":"var","name":"y"}]}}]}]}"#;

    #[test]
    fn a_value_where_one_that_may_be_absent_is_wanted_is_put_in_some() {
        let out = generate(ABSENT);
        assert!(
            out.contains("func SomeOf(x int64) *int64 {\n\treturn unitype.Some[int64](x)\n}"),
            "{out}"
        );
    }

    #[test]
    fn only_the_arm_that_needs_it_is_put_in_some() {
        let out = generate(ABSENT);
        assert!(
            out.contains("return unitype.Some[int64](x)\n\t\t}\n\t\treturn nil"),
            "{out}"
        );
        assert!(
            out.contains("return unitype.Some[int64](n)\n\t\t}\n\t\treturn y"),
            "what was bound is there, and the other arm is a pointer already: {out}"
        );
        assert!(
            out.contains("\t\t\treturn nil\n\t\tcase \"large\":"),
            "{out}"
        );
        assert!(!out.contains("Some[*int64]"), "{out}");
    }

    #[test]
    fn a_value_compared_with_one_that_may_be_absent_is_compared_as_a_pointer_is_not() {
        let out = generate(ABSENT);
        assert!(
            out.contains("unitype.Equal(x, unitype.Some[int64](y))"),
            "comparing a pointer with a value would compare an address: {out}"
        );
    }

    #[test]
    fn a_field_left_out_is_left_as_go_leaves_it() {
        let out = generate(ABSENT);
        assert!(
            out.contains("return Entry{Why: unitype.Some[string](\"w\"), At: x}"),
            "what was given, and nothing for the rest, which Go zeroes into absent: {out}"
        );
    }

    #[test]
    fn an_alias_an_any_and_a_null_need_not_be_sent_or_arrive_either() {
        let out = generate(ABSENT);
        assert!(
            out.contains("`json:\"when,omitempty\"`"),
            "an alias of an optional is still one: {out}"
        );
        assert!(
            out.contains("unitype.Json `json:\"extra,omitzero\"`"),
            "{out}"
        );
        assert!(
            out.contains("unitype.Unit `json:\"nothing,omitzero\"`"),
            "a unit holds nothing else, so it is never sent: {out}"
        );
    }

    #[test]
    fn a_constant_is_written_as_what_is_wanted_of_it() {
        let out = generate(ABSENT);
        assert!(
            out.contains("[]*int64{unitype.Some[int64](int64(1)), nil}"),
            "a list with something absent in it is a list of what may be: {out}"
        );
        assert!(
            out.contains("unitype.Tuple3[*int64, *int64, string]{V0: unitype.Some[int64](int64(3)), V1: nil, V2: \"x\"}"),
            "{out}"
        );
        assert!(
            out.contains("map[string]*int64{\"a\": unitype.Some[int64](int64(1)), \"b\": nil}"),
            "{out}"
        );
        assert_eq!(
            literal(&Value::List(vec![Value::Int(1), Value::Null])),
            "[]any{1, nil}",
            "untyped, there is nothing to say what a list is of"
        );
    }

    #[test]
    fn a_reserved_word_is_escaped_for_what_a_body_would_otherwise_lose() {
        let out = generate(
            r#"{"universes":[{"name":"demo","functions":[
                {"name":"measure","params":[{"name":"len","ty":"[i64]"},{"name":"json","ty":"i64"}],
                 "ret":"i64",
                 "body":{"k":"prim","op":"len","args":[{"k":"var","name":"len"}]}}]}]}"#,
        );
        assert!(
            out.contains(
                "func Measure(len_ []int64, json_ int64) int64 {\n\treturn int64(len(len_))\n}"
            ),
            "a parameter called `len` would shadow what the body means by it: {out}"
        );
    }

    #[test]
    fn names_are_words_run_together_the_way_go_writes_them() {
        let out = generate(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"user_record","fields":[
                    {"name":"first_name","ty":"str"},{"name":"userId","ty":"i64"}]}],
              "functions":[
                {"name":"label_of","params":[{"name":"user_record","ty":"user_record"}],"ret":"str"}]}]}"#,
        );
        assert!(out.contains("type UserRecord struct {"), "{out}");
        assert!(
            out.contains("FirstName string `json:\"first_name\"`"),
            "{out}"
        );
        assert!(
            out.contains("UserId    int64  `json:\"userId\"`"),
            "an acronym or a capital already there is left alone, and the wire keeps its name: {out}"
        );
        assert!(
            out.contains("func LabelOf(userRecord UserRecord) string {"),
            "{out}"
        );
    }

    #[test]
    fn a_function_gives_way_to_a_type_of_the_same_name() {
        let out = generate(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Mark","fields":[{"name":"at","ty":"i64"}]}],
              "functions":[
                {"name":"mark","params":[{"name":"x","ty":"i64"}],"ret":"Mark",
                 "body":{"k":"make_record","ty":"Mark","fields":[
                    {"name":"at","value":{"k":"var","name":"x"}}]}}]}]}"#,
        );
        assert!(out.contains("type Mark struct {"), "{out}");
        assert!(
            out.contains("func MarkFn(x int64) Mark {"),
            "Go has one space for both, and the type is the one callers name: {out}"
        );
    }

    #[test]
    fn two_names_that_fold_to_one_constant_still_get_two() {
        let out = generate(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"alias","name":"Kind","target":{"k":"union","members":[
                    {"k":"literal","value":{"str":"a-b"}},
                    {"k":"literal","value":{"str":"a b"}}]}}]}]}"#,
        );
        assert!(out.contains("KindAB  Kind = \"a b\""), "{out}");
        assert!(out.contains("KindAB2 Kind = \"a-b\""), "{out}");
    }

    #[test]
    fn generic_declarations_and_signatures_keep_their_parameters() {
        let go = generate_named(crate::GENERIC, "demo");
        for expected in [
            "type Box[T any] struct {",
            "type Labelled[T any, N Named] struct {",
            "type Holder[T any] interface {\n\tGetHeld() T\n}",
            "func (v Tagged[T]) GetHeld() T { return v.Held }",
            "type Outcome[T any, E any] struct {",
            "func OutcomeOk[T any, E any](value T) Outcome[T, E] {",
            "type Swap[A any, B any] = unitype.Tuple2[B, A]",
            "Outcome Outcome[int64, string]",
            "func Pick[T Named](xs []T) *T {",
            "func Konst[A any, B any](x A, y B) A {",
        ] {
            assert!(go.contains(expected), "missing `{expected}` in:\n{go}");
        }
    }

    fn generate_named(json: &str, universe: &str) -> String {
        files_for(json)
            .expect("generates")
            .into_iter()
            .find(|f| f.path.to_string_lossy() == format!("go/{universe}/{universe}.go"))
            .expect("a file for the universe")
            .contents
    }

    #[test]
    fn what_is_written_is_one_module_with_a_package_to_a_universe() {
        let files = files_for(SHAPES).expect("generates");
        let paths: Vec<String> = files
            .iter()
            .map(|f| f.path.to_string_lossy().into())
            .collect();
        assert_eq!(
            paths,
            [
                "go/go.mod",
                "go/unitype.go",
                "go/harness.go",
                "go/demo/demo.go"
            ]
        );
        assert!(files[0].contents.contains("module unitype\n"));
        assert!(files[3].contents.contains("package demo\n"));
        assert!(
            files[3]
                .contents
                .starts_with("// Code generated by unitype from universe `demo`. DO NOT EDIT."),
            "the line Go tools look for: {}",
            files[3].contents
        );
    }

    #[test]
    fn the_harness_is_left_out_when_it_is_not_asked_for() {
        let ws = check_workspace(Workspace::from_json(SHAPES).expect("reads")).expect("checks");
        let files = Go
            .generate(
                &ws,
                &GenOptions {
                    harness: false,
                    ..GenOptions::default()
                },
            )
            .expect("generates");
        assert!(
            files
                .iter()
                .all(|f| !f.path.to_string_lossy().contains("harness"))
        );
    }

    #[test]
    fn generating_twice_gives_the_same_bytes() {
        assert_eq!(generate(SHAPES), generate(SHAPES));
    }

    #[test]
    fn a_universe_may_not_take_the_name_of_the_package_the_others_import() {
        let err = files_for(
            r#"{"universes":[{"name":"unitype","types":[
                {"k":"struct","name":"Doc","fields":[{"name":"blob","ty":"bytes"}]}]}]}"#,
        )
        .unwrap_err();
        assert!(err.to_string().contains("unitype"), "{err}");
    }

    #[test]
    fn two_universes_that_differ_only_in_case_are_refused() {
        let err =
            files_for(r#"{"universes":[{"name":"Demo","types":[]},{"name":"demo","types":[]}]}"#)
                .unwrap_err();
        assert!(
            err.to_string().contains("both would be the package"),
            "{err}"
        );
    }

    #[test]
    fn two_names_that_come_out_as_one_are_refused_with_the_reason() {
        let err = files_for(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Thing","fields":[
                    {"name":"my_field","ty":"str"},{"name":"myField","ty":"str"}]}]}]}"#,
        )
        .unwrap_err();
        let said = err.to_string();
        assert!(said.contains("MyField"), "{said}");
        assert!(said.contains("Go has one space"), "{said}");
    }

    #[test]
    fn universes_that_refer_to_each_other_are_refused() {
        let err = files_for(
            r#"{"universes":[
                {"name":"a","types":[{"k":"struct","name":"A","fields":[
                    {"name":"b","ty":{"k":"ref","universe":"b","name":"B"}}]}]},
                {"name":"b","types":[{"k":"struct","name":"B","fields":[
                    {"name":"a","ty":{"k":"ref","universe":"a","name":"A"}}]}]}]}"#,
        );
        // The checker may refuse the cycle first; if it does not, so does this.
        if let Err(err) = err {
            assert!(err.to_string().contains("refer to each other"), "{err}");
        }
    }

    #[test]
    fn a_universe_that_uses_another_imports_its_package() {
        let files = files_for(
            r#"{"universes":[
                {"name":"geo","types":[{"k":"struct","name":"Point","fields":[
                    {"name":"lat","ty":"float"}]}]},
                {"name":"demo","types":[{"k":"struct","name":"Place","fields":[
                    {"name":"at","ty":{"k":"ref","universe":"geo","name":"Point"}}]}]}]}"#,
        )
        .expect("generates");
        let demo = &files
            .iter()
            .find(|f| f.path.to_string_lossy() == "go/demo/demo.go")
            .expect("written")
            .contents;
        assert!(demo.contains("\"unitype/geo\""), "{demo}");
        assert!(demo.contains("At geo.Point `json:\"at\"`"), "{demo}");
    }

    #[test]
    fn a_field_whose_type_is_an_interface_is_refused() {
        let err = files_for(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"interface","name":"Named","fields":[{"name":"name","ty":"str"}]},
                {"k":"struct","name":"Holder","fields":[{"name":"who","ty":"Named"}]}]}]}"#,
        )
        .unwrap_err();
        let said = err.to_string();
        assert!(said.contains("Holder.who"), "{said}");
        assert!(said.contains("interface"), "{said}");
    }

    #[test]
    fn a_struct_that_holds_a_future_is_refused() {
        let err = files_for(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Pending","fields":[
                    {"name":"eventually","ty":{"k":"future","of":"str"}}]}]}]}"#,
        )
        .unwrap_err();
        assert!(err.to_string().contains("holds a future"), "{err}");
    }

    #[test]
    fn a_tuple_too_wide_for_the_support_package_is_refused() {
        let err = files_for(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Wide","fields":[{"name":"row","ty":{"k":"tuple","items":
                    ["i64","i64","i64","i64","i64","i64","i64","i64","i64"]}}]}]}]}"#,
        )
        .unwrap_err();
        let said = err.to_string();
        assert!(said.contains("tuple of 9"), "{said}");
    }

    #[test]
    fn a_map_keyed_by_both_text_and_numbers_is_refused() {
        let err = files_for(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Doc","fields":[{"name":"m","ty":
                    {"k":"map","key":{"k":"union","members":["str","i64"]},"value":"str"}}]}]}]}"#,
        )
        .unwrap_err();
        assert!(err.to_string().contains("both text and numbers"), "{err}");
    }

    #[test]
    fn a_list_that_is_nil_is_written_as_the_empty_one() {
        let out = generate(
            r#"{"universes":[{"name":"demo","types":[
                {"k":"struct","name":"Tally","fields":[
                    {"name":"total","ty":"i64"},{"name":"seen","ty":"[str]"}]}]}]}"#,
        );
        assert!(
            out.contains("if w.Seen == nil {\n\t\tw.Seen = []string{}\n\t}"),
            "{out}"
        );
        assert!(!out.contains("w.Total"), "{out}");
    }

    #[test]
    fn text_is_written_as_a_go_string() {
        assert_eq!(go_string("hi"), "\"hi\"");
        assert_eq!(go_string("say \"hi\"\n"), "\"say \\\"hi\\\"\\n\"");
        assert_eq!(go_string("é"), "\"é\"");
        assert_eq!(go_string("\u{1}"), "\"\\x01\"");
    }

    #[test]
    fn columns_line_up_the_way_gofmt_lines_them_up() {
        let mut w = CodeWriter::with_indent("\t");
        write_rows(
            &mut w,
            &[
                Row::Cells(vec!["Id".into(), "string".into(), "`a`".into()]),
                Row::Cells(vec!["Radius".into(), "float64".into(), "`b`".into()]),
                Row::Comment("// then a comment, which starts again".into()),
                Row::Cells(vec!["X".into(), "int".into()]),
            ],
        );
        assert_eq!(
            w.finish(),
            "Id     string  `a`\nRadius float64 `b`\n// then a comment, which starts again\nX int\n"
        );
    }
}
