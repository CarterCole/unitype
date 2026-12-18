// The combinator birds, proved in Node.
//
// The same proofs as proofs/combinators.py, written out again: the identity,
// kestrel and kite as themselves, and `combinator_test::explain`, which unfolds
// a bird's derivation from proofs/birds.json down to S and K, applies it to
// fresh variables, reduces it in normal order, and compares the normal form
// with the bird's equation. Conform holds this file and the Python one to the
// same answers.
//
// The harness this imports is generated: run `unitype gen` in the project
// first, and it appears under generated/typescript. Node 24 or later runs this
// file as it is, by dropping the types.

import { readFileSync } from "node:fs";

import { unitypeMain } from "../generated/typescript/unitype_harness.ts";

// The same limit as every other proof: past it, a term has no normal form.
const LIMIT = 1000;

// An atom (S, K, or a variable), or an application of a function to an argument.
type Term = string | [Term, Term];

type Bird = { name: string; symbol: string; derivation: string; vars: string; body?: string };

type Verdict = { held: boolean; reason: string | null; normal_form: string | null };

class NoNormalForm extends Error {}

function parse(text: string): Term {
  const tokens = text.match(/[()]|[^\s()]+/g) ?? [];
  let pos = 0;
  const application = (): Term => {
    let term: Term | null = null;
    while (pos < tokens.length && tokens[pos] !== ")") {
      let arg: Term;
      if (tokens[pos] === "(") {
        pos += 1;
        arg = application();
        pos += 1; // the closing parenthesis
      } else {
        arg = tokens[pos];
        pos += 1;
      }
      term = term === null ? arg : [term, arg];
    }
    if (term === null) throw new Error(`an empty term in ${JSON.stringify(text)}`);
    return term;
  };
  return application();
}

function spine(term: Term): [string, Term[]] {
  const args: Term[] = [];
  while (typeof term !== "string") {
    args.push(term[1]);
    term = term[0];
  }
  return [term, args.reverse()];
}

const applyAll = (head: Term, args: Term[]): Term => args.reduce<Term>((f, a) => [f, a], head);

function show(term: Term): string {
  const [head, args] = spine(term);
  return [head, ...args.map((a) => (typeof a === "string" ? a : `(${show(a)})`))].join(" ");
}

const same = (x: Term, y: Term): boolean =>
  typeof x === "string" || typeof y === "string"
    ? x === y
    : same(x[0], y[0]) && same(x[1], y[1]);

// Replaces every bird by its derivation, until only S and K are left.
function unfold(term: Term, table: Map<string, Term>): Term {
  if (typeof term !== "string") return [unfold(term[0], table), unfold(term[1], table)];
  const derivation = table.get(term);
  return derivation === undefined ? term : unfold(derivation, table);
}

// Normal order: contract the head redex while there is one, then normalize the
// arguments from left to right. It reaches the normal form whenever the term
// has one.
function normalize(term: Term): Term {
  let steps = 0;
  const go = (term: Term): Term => {
    for (;;) {
      const [head, args] = spine(term);
      if (head === "S" && args.length >= 3) {
        const [x, y, z] = args;
        term = applyAll([[x, z], [y, z]], args.slice(3));
      } else if (head === "K" && args.length >= 2) {
        term = applyAll(args[0], args.slice(2));
      } else {
        return applyAll(head, args.map(go));
      }
      steps += 1;
      if (steps > LIMIT) throw new NoNormalForm();
    }
  };
  return go(term);
}

const birds: Bird[] = JSON.parse(
  readFileSync(new URL("./birds.json", import.meta.url), "utf8"),
).birds;

function explain(name: string): Verdict {
  const table = new Map<string, Term>();
  const bird = birds.find((b) => b.name === name);
  if (bird === undefined) throw new Error(`no bird named ${name}`);
  for (const earlier of birds.slice(0, birds.indexOf(bird))) {
    // S and K are their own derivations: they are what everything unfolds to.
    if (earlier.derivation !== earlier.symbol) table.set(earlier.symbol, parse(earlier.derivation));
  }
  const term = applyAll(unfold(parse(bird.derivation), table), [...bird.vars]);
  let normal: Term;
  try {
    normal = normalize(term);
  } catch (e) {
    if (e instanceof NoNormalForm) return { held: false, reason: "no_normal_form", normal_form: null };
    throw e;
  }
  const held = bird.body !== undefined && same(normal, parse(bird.body));
  return { held, reason: held ? null : "mismatch", normal_form: show(normal) };
}

unitypeMain({
  "combinator_test.explain": explain,
  "combinators.identity": <X>(a: X): X => a,
  "combinators.kestrel": <X, Y>(a: X, _b: Y): X => a,
  "combinators.kite": <X, Y>(_a: X, b: Y): Y => b,
});
