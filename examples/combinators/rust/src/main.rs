//! The combinator birds, proved in Rust.
//!
//! The same proofs as proofs/combinators.py and proofs/combinators.ts: the
//! identity, kestrel and kite as themselves, and `combinator_test::explain`,
//! which unfolds a bird's derivation down to S and K, applies it to fresh
//! variables, reduces it in normal order, and compares the normal form with the
//! bird's equation. The table of derivations is the same file the other proofs
//! read, built into the binary.
//!
//! Python and TypeScript get a generated harness; Rust gets the loop at the
//! bottom of this file: one JSON request per line in, one answer per line out.

use std::collections::HashMap;
use std::io::{self, BufRead, Write};
use std::rc::Rc;

use serde_json::{Value, json};

/// The derivations, shared with the other proofs.
const BIRDS: &str = include_str!("../../proofs/birds.json");

/// The same limit as every other proof: past it, a term has no normal form.
const LIMIT: usize = 1000;

/// An atom (S, K, or a variable), or an application of a function to an
/// argument. Shared, since a contraction of S copies its third argument.
#[derive(PartialEq)]
enum Term {
    Atom(String),
    App(Rc<Term>, Rc<Term>),
}

type T = Rc<Term>;

fn app(f: T, a: T) -> T {
    Rc::new(Term::App(f, a))
}

fn atom(name: &str) -> T {
    Rc::new(Term::Atom(name.to_owned()))
}

fn apply_all(head: T, args: impl IntoIterator<Item = T>) -> T {
    args.into_iter().fold(head, app)
}

fn parse(text: &str) -> Result<T, String> {
    let mut tokens = Vec::new();
    for word in text.split_whitespace() {
        let mut rest = word;
        while !rest.is_empty() {
            let cut = rest.find(['(', ')']).unwrap_or(rest.len());
            if cut == 0 {
                tokens.push(&rest[..1]);
                rest = &rest[1..];
            } else {
                tokens.push(&rest[..cut]);
                rest = &rest[cut..];
            }
        }
    }
    let mut pos = 0;
    application(&tokens, &mut pos).ok_or_else(|| format!("an empty term in {text:?}"))
}

fn application(tokens: &[&str], pos: &mut usize) -> Option<T> {
    let mut term: Option<T> = None;
    while *pos < tokens.len() && tokens[*pos] != ")" {
        let arg = if tokens[*pos] == "(" {
            *pos += 1;
            let inner = application(tokens, pos)?;
            *pos += 1; // the closing parenthesis
            inner
        } else {
            *pos += 1;
            atom(tokens[*pos - 1])
        };
        term = Some(match term {
            None => arg,
            Some(f) => app(f, arg),
        });
    }
    term
}

fn spine(mut term: &T) -> (&str, Vec<T>) {
    let mut args = Vec::new();
    loop {
        match &**term {
            Term::App(f, a) => {
                args.push(a.clone());
                term = f;
            }
            Term::Atom(name) => {
                args.reverse();
                return (name, args);
            }
        }
    }
}

fn show(term: &T) -> String {
    let (head, args) = spine(term);
    let mut out = head.to_owned();
    for arg in &args {
        out.push(' ');
        match &**arg {
            Term::Atom(name) => out.push_str(name),
            Term::App(..) => out.push_str(&format!("({})", show(arg))),
        }
    }
    out
}

/// Replaces every bird by its derivation, until only S and K are left.
fn unfold(term: &T, table: &HashMap<String, T>) -> T {
    match &**term {
        Term::App(f, a) => app(unfold(f, table), unfold(a, table)),
        Term::Atom(name) => match table.get(name) {
            Some(derivation) => unfold(derivation, table),
            None => term.clone(),
        },
    }
}

/// Normal order: contract the head redex while there is one, then normalize
/// the arguments from left to right. It reaches the normal form whenever the
/// term has one, and `None` means it went past the limit.
fn normalize(term: T, steps: &mut usize) -> Option<T> {
    let mut term = term;
    loop {
        let (head, args) = spine(&term);
        term = match (head, args.len()) {
            ("S", n) if n >= 3 => {
                let (x, y, z) = (args[0].clone(), args[1].clone(), args[2].clone());
                let contracted = app(app(x, z.clone()), app(y, z));
                apply_all(contracted, args[3..].iter().cloned())
            }
            ("K", n) if n >= 2 => apply_all(args[0].clone(), args[2..].iter().cloned()),
            _ => {
                let head = atom(head);
                let mut normal = Vec::with_capacity(args.len());
                for arg in args {
                    normal.push(normalize(arg, steps)?);
                }
                return Some(apply_all(head, normal));
            }
        };
        *steps += 1;
        if *steps > LIMIT {
            return None;
        }
    }
}

fn explain(name: &str) -> Result<Value, String> {
    let birds: Value = serde_json::from_str(BIRDS).map_err(|e| e.to_string())?;
    let birds = birds["birds"].as_array().ok_or("the table has no birds")?;
    let field = |bird: &Value, key: &str| bird[key].as_str().map(str::to_owned);
    let mut table = HashMap::new();
    for bird in birds {
        let (symbol, derivation) = (
            field(bird, "symbol").ok_or("a bird with no symbol")?,
            field(bird, "derivation").ok_or("a bird with no derivation")?,
        );
        if bird["name"] != name {
            // S and K are their own derivations: they are what everything
            // unfolds to.
            if derivation != symbol {
                table.insert(symbol, parse(&derivation)?);
            }
            continue;
        }
        let vars = field(bird, "vars").unwrap_or_default();
        let term = apply_all(
            unfold(&parse(&derivation)?, &table),
            vars.chars().map(|v| atom(&v.to_string())),
        );
        let Some(normal) = normalize(term, &mut 0) else {
            return Ok(json!({ "held": false, "reason": "no_normal_form", "normal_form": null }));
        };
        let held = match field(bird, "body") {
            Some(body) => *normal == *parse(&body)?,
            None => false,
        };
        return Ok(json!({
            "held": held,
            "reason": if held { Value::Null } else { json!("mismatch") },
            "normal_form": show(&normal),
        }));
    }
    Err(format!("no bird named {name:?}"))
}

/// One request in, one response out.
///
/// A failure of the proof is reported as an answer, not by exiting: a process
/// that exits non-zero says the environment is broken, which it is not.
fn answer(line: &str) -> Value {
    let request: Value = match serde_json::from_str(line) {
        Ok(request) => request,
        Err(e) => return fail("bad_request", format!("could not read the request: {e}")),
    };
    if request["unitype"] != "1" {
        return fail(
            "bad_version",
            format!("this speaks version 1, not {}", request["unitype"]),
        );
    }
    if request["kind"] != "invoke" {
        return fail("bad_kind", format!("cannot do {}", request["kind"]));
    }
    let args = request["args"].as_array().cloned().unwrap_or_default();
    let arg = |i: usize| args.get(i).cloned().unwrap_or(Value::Null);
    let value = match request["entry"].as_str().unwrap_or_default() {
        "combinator_test.explain" => match arg(0).as_str().map(explain) {
            Some(Ok(verdict)) => verdict,
            Some(Err(why)) => return fail("bad_bird", why),
            None => return fail("bad_arguments", "expected one argument, a bird".into()),
        },
        "combinators.identity" => arg(0),
        "combinators.kestrel" => arg(0),
        "combinators.kite" => arg(1),
        other => {
            return fail(
                "no_such_entry",
                format!("this does not prove {other:?}"),
            );
        }
    };
    json!({ "ok": true, "value": value })
}

fn fail(code: &str, message: String) -> Value {
    json!({ "ok": false, "error": { "code": code, "message": message } })
}

fn main() {
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let Ok(line) = line else {
            break;
        };
        if line.trim().is_empty() {
            continue;
        }
        let answer = answer(&line);
        // A parent waiting on the next line would otherwise wait on a buffer.
        if writeln!(out, "{answer}").and_then(|()| out.flush()).is_err() {
            break;
        }
    }
}
