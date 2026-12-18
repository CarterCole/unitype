//! Writing a body, and a value, as Go.
//!
//! Go has statements where a body has expressions. A form that is a single
//! operation is written in place; one that is not — a binding, a conditional, a
//! walk along a list, taking a value apart — is a function literal that is
//! called where it stands, so that it can be an argument, a field, or the other
//! side of an operator like everything else in a body. What that costs is length
//! rather than speed, and what it buys is that every form is written the same
//! way wherever it is.
//!
//! Every such function says what it returns, so writing a body takes knowing
//! what each part of it produces and what the place it stands in wants, which
//! the workspace can say. That is also what settles the one thing the checker is
//! looser about than Go: a value that is there goes where one that may be
//! absent is wanted, and Go wants it said to be there.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

use unitype_core::Ident;
use unitype_core::check::CheckedWorkspace;
use unitype_core::ir::{Expr, FunctionSig, Functor, LiteralValue, PrimOp, Type, TypeDef, TypeRef};
use unitype_core::lang::profile;
use unitype_core::value::Value;

use super::{Ctx, MODULE, export, go_string, string_names};

/// What each name in scope holds, at some point in a body.
type Env = HashMap<Ident, Type>;

/// Writing one signature's body as Go.
pub(crate) struct Body<'a> {
    cx: &'a Ctx<'a>,
    sig: &'a FunctionSig,
    /// Every name this function uses, so that a name made up for a temporary is
    /// not one the body means.
    taken: RefCell<BTreeSet<String>>,
}

/// What an operand is, for the operations that are written differently for
/// each.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Bool,
    Int32,
    Int64,
    Float,
    Text,
}

impl<'a> Body<'a> {
    pub fn new(cx: &'a Ctx<'a>, sig: &'a FunctionSig) -> Self {
        let mut taken: BTreeSet<String> = cx.packages.clone();
        for param in &sig.params {
            taken.insert(cx.local(&param.name));
        }
        if let Some(body) = &sig.body {
            body.walk(&mut |e| match e {
                Expr::Var { name } | Expr::Let { name, .. } => {
                    taken.insert(cx.local(name));
                }
                Expr::MapThrough { var, .. } | Expr::Case { var, .. } => {
                    taken.insert(cx.local(var));
                }
                Expr::Fold { acc, item, .. } => {
                    taken.insert(cx.local(acc));
                    taken.insert(cx.local(item));
                }
                Expr::Match { arms, .. } => {
                    for arm in arms {
                        if let Some(var) = &arm.var {
                            taken.insert(cx.local(var));
                        }
                    }
                }
                _ => {}
            });
        }
        Self {
            cx,
            sig,
            taken: RefCell::new(taken),
        }
    }

    /// The whole of a function's body, as the expression it returns.
    pub fn function(&self, expr: &Expr) -> String {
        let env: Env = self
            .sig
            .params
            .iter()
            .map(|p| (p.name.clone(), p.ty.clone()))
            .collect();
        self.expression(expr, &env, Some(&self.sig.ret))
    }

    fn ws(&self) -> &CheckedWorkspace {
        self.cx.ws
    }

    /// A name for something the body does not name itself.
    fn fresh(&self, stem: &str) -> String {
        let mut taken = self.taken.borrow_mut();
        let mut candidate = stem.to_string();
        let mut n = 2;
        while !taken.insert(candidate.clone()) {
            candidate = format!("{stem}{n}");
            n += 1;
        }
        candidate
    }

    /// Writes `expr`, where `env` says what each name holds and `wanted` is
    /// what the place it stands in expects, when that place says.
    fn expression(&self, expr: &Expr, env: &Env, wanted: Option<&Type>) -> String {
        let cx = self.cx;
        match expr {
            // A binding, a conditional, and taking a value apart each hand on
            // what is wanted to whatever produces their result, so `Some` goes
            // on the one arm that needs it rather than round all of them.
            Expr::Let { name, value, body } => {
                let bound = self.ws().type_of_expr(value, env).unwrap_or(Type::Any);
                let mut inner = env.clone();
                inner.insert(name.clone(), bound.clone());
                let local = cx.local(name);
                let result = self.arms(wanted, expr, env);
                self.closure(
                    &result,
                    vec![
                        declare(
                            &local,
                            &cx.spell(&bound),
                            &self.expression(value, env, Some(&bound)),
                        ),
                        format!("_ = {local}"),
                        format!("return {}", self.expression(body, &inner, Some(&result))),
                    ],
                )
            }
            Expr::If {
                cond,
                then,
                otherwise,
            } => {
                let result = self.arms(wanted, expr, env);
                self.closure(
                    &result,
                    vec![
                        block(
                            format!("if {}", bare(&self.expression(cond, env, None))),
                            vec![format!(
                                "return {}",
                                self.expression(then, env, Some(&result))
                            )],
                        ),
                        format!("return {}", self.expression(otherwise, env, Some(&result))),
                    ],
                )
            }
            Expr::Case {
                value,
                var,
                some,
                none,
            } => {
                let result = self.arms(wanted, expr, env);
                let subject = self.ws().type_of_expr(value, env);
                let inside = subject.map(|t| match self.ws().expand_alias(&t) {
                    Type::Optional { of } => Some(*of),
                    // Only `null` gets here, so the present arm binds something
                    // that is never there.
                    _ => None,
                });
                let local = cx.local(var);
                let mut statements = Vec::new();
                match inside {
                    Some(Some(inside)) => {
                        let mut present = env.clone();
                        present.insert(var.clone(), inside);
                        statements.push(block(
                            format!(
                                "if {local} := {}; {local} != nil",
                                self.expression(value, env, None)
                            ),
                            vec![
                                format!("{local} := *{local}"),
                                format!("_ = {local}"),
                                format!(
                                    "return {}",
                                    self.expression(some, &present, Some(&result))
                                ),
                            ],
                        ));
                    }
                    _ => statements.push(format!("_ = {}", self.expression(value, env, None))),
                }
                statements.push(format!(
                    "return {}",
                    self.expression(none, env, Some(&result))
                ));
                self.closure(&result, statements)
            }
            Expr::Match { ty, value, arms } => {
                let result = self.arms(wanted, expr, env);
                let variants = self.ws().variants_of(ty).unwrap_or_default();
                let fields = self
                    .ws()
                    .ref_target_of(ty)
                    .and_then(|q| self.ws().def(&q))
                    .and_then(|d| match d {
                        TypeDef::Enum(e) => Some(cx.variant_fields(e)),
                        _ => None,
                    })
                    .unwrap_or_default();
                let temp = self.fresh("v");
                let mut cases = Vec::new();
                for arm in arms {
                    let mut inner = env.clone();
                    let mut statements = Vec::new();
                    let payload = variants.iter().find(|v| v.name == arm.tag);
                    let field = fields
                        .iter()
                        .find(|(tag, _)| tag == &arm.tag)
                        .and_then(|(_, field)| field.as_ref());
                    if let (Some(var), Some(variant), Some(field)) = (&arm.var, payload, field) {
                        inner.insert(var.clone(), variant.payload.clone());
                        let local = cx.local(var);
                        statements.push(format!("{local} := {temp}.{field}"));
                        statements.push(format!("_ = {local}"));
                    }
                    statements.push(format!(
                        "return {}",
                        self.expression(&arm.body, &inner, Some(&result))
                    ));
                    cases.push((go_string(arm.tag.as_str()), statements));
                }
                let mut switch = vec![format!(
                    "switch {temp} := {}; {temp}.Tag {{",
                    self.expression(value, env, None)
                )];
                for (tag, statements) in cases {
                    switch.push(format!("case {tag}:"));
                    switch.push(indent(&statements.join("\n")));
                }
                switch.push("}".into());
                self.closure(
                    &result,
                    vec![
                        switch.join("\n"),
                        format!("panic({})", go_string("an enum has no variant but its own")),
                    ],
                )
            }
            _ => {
                // What is wanted of the value itself, once it is said to be
                // there.
                let within = wanted.map(|w| match self.ws().expand_alias(w) {
                    Type::Optional { of } => *of,
                    _ => w.clone(),
                });
                let text = self.value(expr, env, within.as_ref());
                if self.needs_some(expr, env, wanted) {
                    let inner = within.as_ref().map(|t| cx.spell(t)).unwrap_or_default();
                    format!("{MODULE}.Some[{inner}]({text})")
                } else {
                    text
                }
            }
        }
    }

    /// Writes an expression that is not a branch, where `wanted` is what is
    /// expected of it with any pointer round it already accounted for.
    fn value(&self, expr: &Expr, env: &Env, wanted: Option<&Type>) -> String {
        let cx = self.cx;
        match expr {
            Expr::Lit { value } => {
                let target = wanted
                    .cloned()
                    .or_else(|| self.ws().type_of_expr(expr, env))
                    .unwrap_or(Type::Any);
                typed(cx, value, &target)
            }
            Expr::Var { name } => cx.local(name),
            Expr::Field { of, name } => {
                format!("{}.{}", self.expression(of, env, None), export(name))
            }
            Expr::MakeRecord { ty, fields } => {
                let declared = self.ws().fields_of(ty).unwrap_or_default();
                // A field left out is one that is not there, which is what Go
                // leaves a field as when nothing is said.
                let parts: Vec<String> = fields
                    .iter()
                    .map(|f| {
                        let field = declared.iter().find(|d| d.name == f.name);
                        format!(
                            "{}: {}",
                            export(&f.name),
                            self.expression(&f.value, env, field.map(|d| &d.ty))
                        )
                    })
                    .collect();
                format!("{}{{{}}}", self.named(ty, wanted), parts.join(", "))
            }
            Expr::MakeList { items } => {
                let element = match wanted.map(|w| self.ws().expand_alias(w)) {
                    Some(Type::List { of }) => Some(*of),
                    _ => self.ws().type_of_expr(expr, env).and_then(|t| {
                        match self.ws().expand_alias(&t) {
                            Type::List { of } => Some(*of),
                            _ => None,
                        }
                    }),
                }
                .unwrap_or(Type::Never);
                let parts: Vec<String> = items
                    .iter()
                    .map(|i| self.expression(i, env, Some(&element)))
                    .collect();
                format!("[]{}{{{}}}", cx.spell(&element), parts.join(", "))
            }
            Expr::MakeTuple { items } => {
                let slots: Vec<Type> = match wanted.map(|w| self.ws().expand_alias(w)) {
                    Some(Type::Tuple { items: slots }) if slots.len() == items.len() => slots,
                    _ => items
                        .iter()
                        .map(|i| self.ws().type_of_expr(i, env).unwrap_or(Type::Any))
                        .collect(),
                };
                let parts: Vec<String> = items
                    .iter()
                    .zip(&slots)
                    .enumerate()
                    .map(|(n, (i, slot))| format!("V{n}: {}", self.expression(i, env, Some(slot))))
                    .collect();
                format!(
                    "{}{{{}}}",
                    cx.spell(&Type::Tuple { items: slots }),
                    parts.join(", ")
                )
            }
            Expr::MakeVariant { ty, tag, value } => {
                let payload = self
                    .ws()
                    .variants_of(ty)
                    .and_then(|vs| vs.into_iter().find(|x| &x.name == tag))
                    .map(|x| x.payload);
                let build = cx.qualify(
                    ty.universe.as_ref().or(cx.universe),
                    cx.constructor(&ty.name, tag),
                );
                let args = self.arguments(ty, wanted);
                let carried = value
                    .as_ref()
                    .map(|v| self.expression(v, env, payload.as_ref()))
                    .unwrap_or_default();
                format!("{build}{args}({carried})")
            }
            Expr::Call { sig, args } => {
                let params = self.ws().sig(sig).map(|s| s.params.as_slice());
                let parts: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(n, a)| {
                        let param = params.and_then(|ps| ps.get(n)).map(|p| &p.ty);
                        self.expression(a, env, param)
                    })
                    .collect();
                let called = cx.qualify(Some(&sig.universe), cx.function(&sig.universe, &sig.name));
                format!("{called}({})", parts.join(", "))
            }
            Expr::MapThrough {
                functor,
                value,
                var,
                body,
            } => {
                let mut inner = env.clone();
                let subject = self.ws().type_of_expr(value, env);
                if let Some(subject) = subject {
                    if let Some((_, inside)) = Functor::split(&self.ws().expand_alias(&subject)) {
                        inner.insert(var.clone(), inside.clone());
                    }
                }
                // What each thing inside the result is: what is wanted there,
                // or what the body comes to.
                let each = self.inside(*functor, wanted, expr, env, &inner, body);
                let spelled = cx.spell(&each);
                let local = cx.local(var);
                let subject = self.expression(value, env, None);
                let inner_text = self.expression(body, &inner, Some(&each));
                match functor {
                    Functor::List => {
                        let out = self.fresh("out");
                        self.closure(
                            &format!("[]{spelled}"),
                            vec![
                                format!("{out} := []{spelled}{{}}"),
                                block(
                                    format!("for _, {local} := range {subject}"),
                                    vec![
                                        format!("_ = {local}"),
                                        format!("{out} = append({out}, {inner_text})"),
                                    ],
                                ),
                                format!("return {out}"),
                            ],
                        )
                    }
                    // Absent stays absent.
                    Functor::Optional => self.closure(
                        &format!("*{spelled}"),
                        vec![
                            block(
                                format!("if {local} := {subject}; {local} != nil"),
                                vec![
                                    format!("{local} := *{local}"),
                                    format!("_ = {local}"),
                                    format!("return {MODULE}.Some[{spelled}]({inner_text})"),
                                ],
                            ),
                            "return nil".into(),
                        ],
                    ),
                    // Waiting is blocking, so the value is there to be used.
                    Functor::Future => self.closure(
                        &spelled,
                        vec![
                            format!("{local} := {subject}"),
                            format!("_ = {local}"),
                            format!("return {inner_text}"),
                        ],
                    ),
                }
            }
            Expr::Prim { op, args } => self.operation(*op, args, env),
            Expr::Fold {
                list,
                init,
                acc,
                item,
                body,
                ..
            } => {
                // The starting value and every step are one type, the one
                // carried, which is also what the fold as a whole produces.
                let carried = self.ws().type_of_expr(expr, env).unwrap_or(Type::Any);
                let mut inner = env.clone();
                inner.insert(acc.clone(), carried.clone());
                let element = self.ws().type_of_expr(list, env).and_then(|t| {
                    match self.ws().expand_alias(&t) {
                        Type::List { of } => Some(*of),
                        _ => None,
                    }
                });
                if let Some(element) = element {
                    inner.insert(item.clone(), element);
                }
                let (acc, item) = (cx.local(acc), cx.local(item));
                let step = self.expression(body, &inner, Some(&carried));
                // A step that carries on what it was given changes nothing,
                // and Go would say so.
                let mut each = vec![format!("_ = {item}")];
                if step != acc {
                    each.push(format!("{acc} = {step}"));
                }
                self.closure(
                    &carried,
                    vec![
                        declare(
                            &acc,
                            &cx.spell(&carried),
                            &self.expression(init, env, Some(&carried)),
                        ),
                        block(
                            format!(
                                "for _, {item} := range {}",
                                self.expression(list, env, None)
                            ),
                            each,
                        ),
                        format!("return {acc}"),
                    ],
                )
            }
            Expr::Let { .. } | Expr::If { .. } | Expr::Case { .. } | Expr::Match { .. } => {
                unreachable!("a branch is written by `expression`, which hands on what is wanted")
            }
        }
    }

    /// What each thing inside a mapped constructor is: what is wanted inside
    /// the result, if the place says, and otherwise what the body comes to.
    fn inside(
        &self,
        functor: Functor,
        wanted: Option<&Type>,
        expr: &Expr,
        env: &Env,
        inner: &Env,
        body: &Expr,
    ) -> Type {
        if let Some(w) = wanted {
            if let Some((found, inside)) = Functor::split(&self.ws().expand_alias(w)) {
                if found == functor {
                    return inside.clone();
                }
            }
        }
        if let Some(t) = self.ws().type_of_expr(expr, env) {
            if let Some((found, inside)) = Functor::split(&self.ws().expand_alias(&t)) {
                if found == functor {
                    return inside.clone();
                }
            }
        }
        self.ws().type_of_expr(body, inner).unwrap_or(Type::Any)
    }

    /// A function literal written and called where it stands.
    fn closure(&self, result: &impl Spelled, statements: Vec<String>) -> String {
        format!(
            "func() {} {{\n{}\n}}()",
            result.spelled(self.cx),
            indent(&statements.join("\n"))
        )
    }

    /// What the alternatives of a branch are each written as, so that they come
    /// out as one Go type: what the place wants, when it says, and otherwise
    /// what they come to together.
    fn arms(&self, wanted: Option<&Type>, expr: &Expr, env: &Env) -> Type {
        match wanted {
            Some(w) => w.clone(),
            None => self.ws().type_of_expr(expr, env).unwrap_or(Type::Any),
        }
    }

    /// The type a record is built as: its name, and its arguments if it has
    /// any, which Go will not work out from what is in it.
    fn named(&self, ty: &TypeRef, wanted: Option<&Type>) -> String {
        let mut named = ty.clone();
        if named.args.is_empty() {
            if let Some(Type::Ref(from)) = wanted.map(|w| self.ws().expand_alias(w)) {
                if from.name == named.name {
                    named.args = from.args;
                }
            }
        }
        self.cx.reference(&named)
    }

    /// The arguments an enum's constructor is given, if it takes any.
    fn arguments(&self, ty: &TypeRef, wanted: Option<&Type>) -> String {
        let args = if ty.args.is_empty() {
            match wanted.map(|w| self.ws().expand_alias(w)) {
                Some(Type::Ref(from)) if from.name == ty.name => from.args,
                _ => Vec::new(),
            }
        } else {
            ty.args.clone()
        };
        if args.is_empty() {
            String::new()
        } else {
            let spelled: Vec<String> = args.iter().map(|a| self.cx.spell(a)).collect();
            format!("[{}]", spelled.join(", "))
        }
    }

    /// What an operand is, if it is one of the kinds an operation is written
    /// for.
    fn scalar(&self, ty: Option<&Type>) -> Option<Scalar> {
        match self.ws().expand_alias(ty?) {
            Type::Bool => Some(Scalar::Bool),
            Type::I32 => Some(Scalar::Int32),
            Type::I64 => Some(Scalar::Int64),
            Type::F64 => Some(Scalar::Float),
            Type::String => Some(Scalar::Text),
            Type::Literal { value } => Some(match value {
                LiteralValue::Bool(_) => Scalar::Bool,
                LiteralValue::Int(_) => Scalar::Int64,
                LiteralValue::Str(_) => Scalar::Text,
            }),
            _ => None,
        }
    }

    /// An integer operand as the 64-bit integer an operation works in.
    fn widened(&self, text: String, of: Option<Scalar>) -> String {
        if of == Some(Scalar::Int32) {
            format!("int64({text})")
        } else {
            text
        }
    }

    fn operation(&self, op: PrimOp, args: &[Expr], env: &Env) -> String {
        let types: Vec<Option<Type>> = args
            .iter()
            .map(|a| self.ws().type_of_expr(a, env))
            .collect();
        let kinds: Vec<Option<Scalar>> = types.iter().map(|t| self.scalar(t.as_ref())).collect();

        match (op, args) {
            (PrimOp::Eq | PrimOp::Ne, [x, y]) => {
                let sign = if op == PrimOp::Eq { "==" } else { "!=" };
                if let (Some(a), Some(b)) = (kinds[0], kinds[1]) {
                    let (a_text, b_text) =
                        (self.expression(x, env, None), self.expression(y, env, None));
                    // Two kinds of integer are compared as the wider.
                    let both = |text: String, kind| {
                        if a != b {
                            self.widened(text, Some(kind))
                        } else {
                            text
                        }
                    };
                    return format!("({} {sign} {})", both(a_text, a), both(b_text, b));
                }
                // Go compares a pointer with a pointer, so a value compared
                // with one that may be absent is said to be there to be
                // compared at all.
                let a = self.expression(x, env, types[1].as_ref());
                let b = self.expression(y, env, types[0].as_ref());
                let same = format!("{MODULE}.Equal({a}, {b})");
                if op == PrimOp::Eq {
                    same
                } else {
                    format!("(!{same})")
                }
            }
            (PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge, [x, y]) => {
                let sign = match op {
                    PrimOp::Lt => "<",
                    PrimOp::Le => "<=",
                    PrimOp::Gt => ">",
                    _ => ">=",
                };
                let a = self.widened(self.expression(x, env, None), kinds[0]);
                let b = self.widened(self.expression(y, env, None), kinds[1]);
                format!("({a} {sign} {b})")
            }
            (PrimOp::Add | PrimOp::Sub | PrimOp::Mul, [x, y]) => {
                let float = kinds[0] == Some(Scalar::Float);
                let name = match (op, float) {
                    (PrimOp::Add, false) => "AddInt",
                    (PrimOp::Sub, false) => "SubInt",
                    (PrimOp::Mul, false) => "MulInt",
                    (PrimOp::Add, true) => "AddFloat",
                    (PrimOp::Sub, true) => "SubFloat",
                    _ => "MulFloat",
                };
                let a = self.widened(self.expression(x, env, None), kinds[0]);
                let b = self.widened(self.expression(y, env, None), kinds[1]);
                format!("{MODULE}.{name}({a}, {b})")
            }
            (PrimOp::Neg, [x]) => {
                let a = self.widened(self.expression(x, env, None), kinds[0]);
                if kinds[0] == Some(Scalar::Float) {
                    format!("(-{a})")
                } else {
                    format!("{MODULE}.NegInt({a})")
                }
            }
            (PrimOp::And, [x, y]) => format!(
                "({} && {})",
                self.expression(x, env, None),
                self.expression(y, env, None)
            ),
            (PrimOp::Or, [x, y]) => format!(
                "({} || {})",
                self.expression(x, env, None),
                self.expression(y, env, None)
            ),
            (PrimOp::Not, [x]) => format!("(!{})", self.expression(x, env, None)),
            // A length is an `int` in Go and an `i64` everywhere else here.
            (PrimOp::Len, [x]) => format!("int64(len({}))", self.expression(x, env, None)),
            _ => unreachable!("the checker holds every operation to its arity"),
        }
    }

    /// Whether what `expr` produces has to be said to be there to be what is
    /// wanted.
    ///
    /// Something that may itself be absent is a pointer already, and `null` is
    /// `nil`; anything else, where something that may be absent is wanted, has
    /// to be put in `Some`.
    fn needs_some(&self, expr: &Expr, env: &Env, wanted: Option<&Type>) -> bool {
        let may_be_absent =
            wanted.is_some_and(|w| matches!(self.ws().expand_alias(w), Type::Optional { .. }));
        if !may_be_absent {
            return false;
        }
        self.ws().type_of_expr(expr, env).is_some_and(|produced| {
            !matches!(
                self.ws().expand_alias(&produced),
                Type::Optional { .. } | Type::Unit
            )
        })
    }
}

/// Something a function literal can be said to return.
trait Spelled {
    fn spelled(&self, cx: &Ctx) -> String;
}

impl Spelled for Type {
    fn spelled(&self, cx: &Ctx) -> String {
        cx.spell(self)
    }
}

impl Spelled for String {
    fn spelled(&self, _: &Ctx) -> String {
        self.clone()
    }
}

impl Spelled for &str {
    fn spelled(&self, _: &Ctx) -> String {
        (*self).to_string()
    }
}

/// Declares a name as holding `value`, which is of `spelled`: as `name := value`
/// when the value says what it is itself, and otherwise with the type written.
fn declare(name: &str, spelled: &str, value: &str) -> String {
    if value.starts_with(&format!("{spelled}(")) || value.starts_with(&format!("{spelled}{{")) {
        format!("{name} := {value}")
    } else {
        format!("var {name} {spelled} = {value}")
    }
}

/// An expression without the brackets round the whole of it, which Go does not
/// want in the head of a statement.
fn bare(text: &str) -> &str {
    let bytes = text.as_bytes();
    if bytes.first() != Some(&b'(') || bytes.last() != Some(&b')') {
        return text;
    }
    let (mut depth, mut quoted, mut escaped) = (0usize, false, false);
    for (at, &b) in bytes.iter().enumerate() {
        if quoted {
            match (escaped, b) {
                (true, _) => escaped = false,
                (false, b'\\') => escaped = true,
                (false, b'"') => quoted = false,
                _ => {}
            }
            continue;
        }
        match b {
            b'"' => quoted = true,
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                // The bracket that opened first closes before the end, so it is
                // not round the whole of it.
                if depth == 0 && at + 1 != bytes.len() {
                    return text;
                }
            }
            _ => {}
        }
    }
    &text[1..text.len() - 1]
}

/// A statement that opens a block, with what is inside it.
fn block(head: String, inside: Vec<String>) -> String {
    format!("{head} {{\n{}\n}}", indent(&inside.join("\n")))
}

/// Text one level further in, line by line.
fn indent(text: &str) -> String {
    text.lines()
        .map(|line| {
            if line.is_empty() {
                String::new()
            } else {
                format!("\t{line}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

// ---------------------------------------------------------------------------
// Values

/// Writes a value as a Go literal of `ty`.
///
/// This is the language's way of writing a literal against its type, and the
/// body writer's way of writing a constant. Every result stands as an argument.
pub fn typed_literal(ws: &CheckedWorkspace, value: &Value, ty: &Type) -> String {
    let profile = profile("go").expect("ships");
    let cx = Ctx::new(ws, &profile, None, &BTreeSet::new());
    typed(&cx, value, ty)
}

fn typed(cx: &Ctx, value: &Value, ty: &Type) -> String {
    match (ty, value) {
        (Type::Ref(r), _) => named_literal(cx, r, value),
        (Type::Optional { .. }, Value::Null) => "nil".into(),
        (Type::Optional { of }, present) => format!(
            "{MODULE}.Some[{}]({})",
            cx.spell(of),
            typed(cx, present, of)
        ),
        (Type::Unit, Value::Null) => format!("{MODULE}.Unit{{}}"),
        (Type::Any | Type::Union { .. } | Type::Record { .. } | Type::Function { .. }, v) => {
            json(v)
        }
        (Type::Never, _) => format!("*new({MODULE}.Never)"),
        // Absence, where the type is not one that says so, is still `nil`: a
        // body reaches this with the type inside a pointer it is about to
        // take.
        (_, Value::Null) => "nil".into(),
        (Type::Literal { value: lit }, v) => typed(cx, v, &lit.base()),
        (Type::Future { of }, v) => typed(cx, v, of),
        (Type::Bool, Value::Bool(b)) => b.to_string(),
        (Type::I32, Value::Int(i)) => format!("int32({i})"),
        (Type::I64, Value::Int(i)) => format!("int64({i})"),
        (Type::F64, Value::Int(i)) => float(*i as f64),
        (Type::F64, Value::Float(f)) => float(*f),
        (Type::String, Value::Str(s)) => go_string(s),
        (Type::Bytes, Value::Bytes(b)) => bytes(b),
        (Type::List { of }, Value::List(items)) => {
            let parts: Vec<String> = items.iter().map(|i| typed(cx, i, of)).collect();
            format!("[]{}{{{}}}", cx.spell(of), parts.join(", "))
        }
        (Type::Tuple { items: types }, Value::Tuple(items)) if types.len() == items.len() => {
            let parts: Vec<String> = types
                .iter()
                .zip(items)
                .enumerate()
                .map(|(n, (t, i))| format!("V{n}: {}", typed(cx, i, t)))
                .collect();
            format!("{}{{{}}}", cx.spell(ty), parts.join(", "))
        }
        (Type::Map { key, value: of }, Value::Map(entries)) => {
            let parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("{}: {}", typed(cx, k, &held_key(cx, key)), typed(cx, v, of)))
                .collect();
            format!("{}{{{}}}", cx.spell(ty), parts.join(", "))
        }
        // An object read against a map type whose keys are text.
        (Type::Map { key, value: of }, Value::Record(entries)) => {
            let parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    let key_value = match held_key(cx, key) {
                        Type::I32 | Type::I64 => k
                            .parse::<i64>()
                            .map(Value::Int)
                            .unwrap_or_else(|_| Value::Str(k.clone())),
                        _ => Value::Str(k.clone()),
                    };
                    format!(
                        "{}: {}",
                        typed(cx, &key_value, &held_key(cx, key)),
                        typed(cx, v, of)
                    )
                })
                .collect();
            format!("{}{{{}}}", cx.spell(ty), parts.join(", "))
        }
        _ => literal(value),
    }
}

/// What the keys of a map are written as.
fn held_key(cx: &Ctx, key: &Type) -> Type {
    match cx.ws.expand_alias(key) {
        Type::Literal { value } => value.base(),
        Type::Union { members } => {
            if members.iter().all(|m| {
                matches!(
                    cx.ws.expand_alias(m),
                    Type::I32
                        | Type::I64
                        | Type::Literal {
                            value: LiteralValue::Int(_)
                        }
                )
            }) {
                Type::I64
            } else {
                Type::String
            }
        }
        other => other,
    }
}

/// Writes a value of a declared type: a record, an alternative of an enum, one
/// of the names a union stands for, or whatever an alias stands for.
fn named_literal(cx: &Ctx, r: &TypeRef, value: &Value) -> String {
    let ws = cx.ws;
    let Some(def) = ws.ref_target_of(r).and_then(|q| ws.def(&q)) else {
        return literal(value);
    };
    match (def, value) {
        (TypeDef::Struct(_), Value::Record(entries)) => {
            let declared = ws.fields_of(r).unwrap_or_default();
            // Declaration order, not whatever order the value arrived in:
            // generated code should look the way the declaration does. A field
            // that is not there is left as Go leaves it.
            let parts: Vec<String> = declared
                .iter()
                .filter_map(|field| {
                    let entry = entries.get(field.name.as_str())?;
                    if matches!(entry, Value::Null) {
                        return None;
                    }
                    Some(format!(
                        "{}: {}",
                        export(&field.name),
                        typed(cx, entry, &field.ty)
                    ))
                })
                .collect();
            format!("{}{{{}}}", cx.reference(r), parts.join(", "))
        }
        (
            TypeDef::Enum(def),
            Value::Variant {
                tag,
                value: payload,
            },
        ) => {
            let Ok(tag_name) = Ident::new(tag.as_str()) else {
                return literal(value);
            };
            let build = cx.qualify(
                r.universe.as_ref().or(cx.universe),
                cx.constructor(&def.name, &tag_name),
            );
            let args = if r.args.is_empty() {
                String::new()
            } else {
                let spelled: Vec<String> = r.args.iter().map(|a| cx.spell(a)).collect();
                format!("[{}]", spelled.join(", "))
            };
            let carried = ws
                .variants_of(r)
                .unwrap_or_default()
                .into_iter()
                .find(|v| v.name.as_str() == tag)
                .filter(|v| !matches!(v.payload, Type::Unit));
            match carried {
                Some(variant) => {
                    format!("{build}{args}({})", typed(cx, payload, &variant.payload))
                }
                None => format!("{build}{args}()"),
            }
        }
        (TypeDef::Alias(alias), v) => match &alias.target {
            Type::Union { members } if members.iter().all(is_string_literal) => {
                let go_name = cx.reference(&TypeRef {
                    args: Vec::new(),
                    ..r.clone()
                });
                let names = string_names(&export(&alias.name), members);
                match v
                    .as_str()
                    .and_then(|text| names.iter().find(|(_, t)| t == text))
                {
                    Some((constant, _)) => {
                        cx.qualify(r.universe.as_ref().or(cx.universe), constant.clone())
                    }
                    None => format!("{go_name}({})", literal(v)),
                }
            }
            Type::Union { members } => {
                // Whichever alternative it actually is decides how it is
                // written, which is what makes a union come out right.
                let mut taken = BTreeSet::new();
                for member in members {
                    let field = super::distinct(super::union_stem(cx, member), &mut taken);
                    if ws.validate(v, member).is_ok() {
                        return format!(
                            "{}{{{field}: {MODULE}.Some[{}]({})}}",
                            cx.reference(r),
                            cx.spell(member),
                            typed(cx, v, member)
                        );
                    }
                }
                literal(v)
            }
            _ => typed(cx, v, &ws.expand_alias(&Type::Ref(r.clone()))),
        },
        _ => literal(value),
    }
}

fn is_string_literal(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Literal {
            value: LiteralValue::Str(_)
        }
    )
}

fn bytes(b: &[u8]) -> String {
    let parts: Vec<String> = b.iter().map(u8::to_string).collect();
    format!("[]byte{{{}}}", parts.join(", "))
}

fn float(f: f64) -> String {
    let plain = format!("{f:?}");
    if plain.contains(['.', 'e', 'E']) {
        plain
    } else {
        format!("{plain}.0")
    }
}

/// Writes a value as the JSON that holds it, which is what an `any` is.
///
/// With no type to say, the shapes JSON has no word for take the escapes the
/// protocol gives them.
fn json(value: &Value) -> String {
    match value {
        Value::Null => format!("{MODULE}.Json(nil)"),
        other => match other.to_json_string() {
            Ok(text) => format!("{MODULE}.Json({})", go_string(&text)),
            Err(_) => format!("{MODULE}.Json(nil)"),
        },
    }
}

/// Builds a named struct from its `field: value` parts.
pub fn record(name: &str, fields: &[(String, String)]) -> String {
    let parts: Vec<String> = fields.iter().map(|(f, v)| format!("{f}: {v}")).collect();
    format!("{name}{{{}}}", parts.join(", "))
}

/// Builds one alternative of a named enum.
pub fn variant(name: &str, tag: &str, payload: Option<&str>) -> String {
    let build = format!("{}{}", name, {
        let mut chars = tag.chars();
        match chars.next() {
            Some(first) => first.to_uppercase().chain(chars).collect::<String>(),
            None => String::new(),
        }
    });
    format!("{build}({})", payload.unwrap_or(""))
}

/// Writes a value as a Go literal, with no type to guide it.
///
/// A list of anything is a list of `any`, and a record is the map it is on the
/// wire, since nothing says what else it could be.
pub fn literal(value: &Value) -> String {
    match value {
        Value::Null => "nil".into(),
        Value::Bool(b) => b.to_string(),
        Value::Int(i) => i.to_string(),
        Value::Float(f) => float(*f),
        Value::Str(s) => go_string(s),
        Value::Bytes(b) => bytes(b),
        Value::List(items) => {
            let parts: Vec<String> = items.iter().map(literal).collect();
            format!("[]any{{{}}}", parts.join(", "))
        }
        Value::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(literal).collect();
            format!("[]any{{{}}}", parts.join(", "))
        }
        Value::Record(fields) => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{}: {}", go_string(k), literal(v)))
                .collect();
            format!("map[string]any{{{}}}", parts.join(", "))
        }
        Value::Map(entries) => {
            let parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("{}: {}", literal(k), literal(v)))
                .collect();
            format!("map[any]any{{{}}}", parts.join(", "))
        }
        Value::Variant { tag, value } => match value.as_ref() {
            Value::Null => format!("map[string]any{{\"$tag\": {}}}", go_string(tag)),
            payload => format!(
                "map[string]any{{\"$tag\": {}, \"value\": {}}}",
                go_string(tag),
                literal(payload)
            ),
        },
    }
}
