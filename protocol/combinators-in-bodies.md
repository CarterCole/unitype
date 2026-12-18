# Combinators in bodies *(proposal)*

A § reference is to the protocol, PROTOCOL.md; a section of this proposal is
called a section.

A design for letting §6 bodies build and pass functions without lambdas, by
adding the combinator birds of `examples/combinators` as expression forms.
Nothing here is built. It comes in two stages: functions inside bodies, which
needs no change to anything frozen, and then functions as values on the wire,
which is a new protocol version.

## 1. What it adds

§6 has no lambdas, so a body cannot make a function: it can call signatures and
visit data, and that is all. Three forms give it functions:

```json
{"k": "sig_ref", "sig": "text::trim"}
{"k": "bird", "name": "bluebird", "args": [f, g]}
{"k": "invoke", "fn": f, "args": [x]}
```

- `sig_ref` is a signature as a function value, typed as the signature's own
  function type.
- `bird` is one of a closed table of birds, given any number of its arguments.
  The table is the 24 typed birds of `combinators.json`. B, C, K, I, S and W
  are enough to express every function; the rest are named shortcuts, the way
  `prim` ops are a closed set.
- `invoke` applies a function value to arguments.

"Trim, then lowercase", passed to `map_through` as its transformation:

```json
{"k": "bird", "name": "bluebird", "args": [
  {"k": "sig_ref", "sig": "text::lower"},
  {"k": "sig_ref", "sig": "text::trim"}]}
```

## 2. Typing

Each bird has a fixed generic type, the principal type of its lambda term.
`bluebird` is `∀X Y R. ((Y) -> R, (X) -> Y, X) -> R`.

- A bird given fewer arguments than it takes is a function of the rest:
  `bluebird(lower, trim)` is `(str) -> str`. A bird given more than it takes
  applies its result to the rest, which is well typed only when the result is
  a function.
- The checker instantiates the bird's type with fresh variables and solves for
  them from the arguments, as generic calls already do. Because unitype has
  subtyping (literals, unions, joins), this is constraint solving, not plain
  unification: the body is checked against the type it is expected to have
  where that is known, and a bird that cannot be solved takes explicit type
  arguments, as `run --at` does.
- The solver has an **occurs check**: a variable cannot be solved as a type
  containing itself. That is what refuses the mockingbird, `S I I`, whose type
  would have to be `A = (A) -> B`, and with it Ω and Y. S, I and K are each
  typable; the term built from them is not.

## 3. Totality

§6 promises that every body finishes. Simply typed terms, and System F terms,
always reach a normal form (strong normalization), and by Church–Rosser that
normal form is unique. Two more rules are needed for that to cover unitype.

**Positivity.** A recursive type can hide self-application from the occurs
check, because the cycle goes through a name:

```
struct Loop { f: (Loop) -> i64 }       invoke(x.f, [x])   runs forever
```

So a declared type may not occur to the left of an arrow in its own
definition, directly or through the other types in its recursive group (§5.4).
This is the strict positivity rule of Coq and Agda. Types that use themselves
only on the right of arrows, or not under arrows at all, are unaffected.

**References are call-graph edges.** §6 requires the call graph among bodies
to be acyclic. A `sig_ref` is an edge as much as a `call` is: a body that passes
a reference to its own signature into something that invokes it is recursion.
The topological sort counts both.

## 4. Cost

Totality is not cheapness. A `fold` whose carried value is a function is
Gödel's System T: everything finishes, but a body can compute Ackermann's
function, which is beyond every class in §1.4, `o_exp` included. That does not
mean higher-order folds must go. Bounds are per signature, so the checker
works out a cost class for each body and holds it to the bound its signature
asks for, if any.

| A `fold` whose carried value is | and whose step uses it | costs |
|---|---|---|
| data | any way | the list's length times the step; nested folds multiply, so polynomial |
| a function | at most once, and not inside another `fold` | a chain of n compositions, so n calls to run: polynomial |
| a function | twice, or inside another `fold` | unbounded: twice is already 2ⁿ, and nesting reaches Ackermann |

The middle row is the rule from Hofmann's work on linear types and
non-size-increasing polynomial time; Bellantoni and Cook's safe recursion is
the same idea for tiers of data. Here it is a count over the step's body, not
a new type system.

- A signature with a bound accepts a body only if its worked-out class fits.
- A signature with no bound accepts any total body, the last row included.
- The interpreter also counts steps against the call's budget (§1.6), as the
  WebAssembly environment counts fuel. The worked-out class is a safe
  overestimate; the meter is what stops a body the checker could not classify
  but a caller is not willing to wait for.

## 5. Cost as a fold

Section 4 says how cost grows. §1.6 already works out how much: a body is
held to its budget by folding the ceilings of what it calls over the body:
adding the axes that add up, taking the largest on the peaks, and the larger
of two arms. That fold
is the same at every node, so it is a map from terms to costs that respects
how terms are put together, a **cost functor**. Combinators extend it to
functions, and the same fold run with other operations answers other
questions.

**What a node costs.** A `sig_ref` costs nothing until it is invoked. A bird
costs nothing of its own: it only routes, so its cost is the cost of the
invocations it makes, in the order it makes them. `bluebird(f, g)` applied to
`x` costs `g` then `f`; `warbler(f, x)` costs `f` once; `kestrel(x, y)` never
touches `y`. So a function value's cost is a function of the costs of what it
references, worked out from its term, and it can be carried in its type, next
to its effect row.

**One fold, several readings.** Sequence and choice are the two ways costs
meet. Which operation each one uses decides what the fold says:

| Reading | in sequence | of two arms | over the proofs of a call | from |
|---|---|---|---|---|
| ceiling | adds up; peaks take the largest | the larger | what the signature promises | budgets (§1.6) |
| best case | adds up; peaks take the largest | the smaller | the cheapest proof's estimate | proofs' estimates |
| expected | adds up; peaks take the largest | weighted by how often each arm runs | the proof the policy picks | proofs' estimates, observed arm frequencies |

Only the ceiling is a promise, which is why §1.6 refuses `est` on a
signature: the other readings come from what proofs say about themselves and
what conform has measured, and are forecasts. The expected reading is exact on
the axes that add up and only an estimate on peaks, since the expected largest
value of two is at least the larger of their expected values.

**Sizes.** A `fold` or `map_through` costs its step once per item, which is why
§1.6 leaves a body unbounded on the axes that add up when it walks a list.
Where the list's length is bounded (`[T; ..100]`), the fold multiplies by the
bound and the body has a ceiling after all. Where it is not, the cost is a
function of the length, `len(xs) × step`, and stays symbolic.

**Higher-order signatures.** This answers how `bind` states a bound. Its cost
depends on the `f` it is given, so its budget is written in terms of its
arguments: `cpu_ms ≤ 1 + len(m) × cost(f).cpu_ms`. The cost functor applied to
a function type gives a function on costs, and a call is checked by putting
the argument's worked-out cost into it. A ceiling with no such terms is the
special case of today's §1.6.

## 6. Effects and budgets

A function value carries the effects (§1.7) of every signature it references,
so a function type gets an effect row, and `invoke` performs the row. A bird's
type is generic in the rows of its arguments: `bluebird(f, g)` has the effects
of `f` and `g` together. A function's cost is charged at `invoke`, not where the
function is built, using its cost from section 5.

## 7. Stage two: functions as values

A closed term, birds applied to `sig_ref`s and data, is plain JSON. If terms are
values, they can be sent, stored and content-addressed. Three things follow:

- **Conformance can call higher-order signatures.** A vector for
  `monad::bind(m, f)` passes `f` as a term.
- **Free theorems can fill function parameters.** §7.6 says a function
  parameter "cannot be tried". The harness can make functions from birds: `K`
  of a token, `I`, a composition of the relabelling.
- **Everything is a literal**, functions included.

**Canonical form.** Reducing a combinator term is not enough: `S K K` and
`S K S` both behave as `I`, but neither has a redex, since S has only two of its
three arguments. The canonical form is instead:

1. η-expand the term to as many arguments as its type gives it, with fresh
   variables for them, and treat each `sig_ref` as a constant;
2. reduce to normal form, which exists and is unique by section 3;
3. abstract the variables back out with one fixed bracket-abstraction
   algorithm, which gives a combinator term again.

Two terms then have one serialization exactly when they are equal up to β and
η, which is decidable for typed terms. What is not decidable is whether two
terms give the same answers once real proofs stand in for the `sig_ref`s, so a
term's address identifies it up to βη, not up to behaviour. §3, §4 and §5 of
the protocol are frozen, so a term as a value is a new version of each.

**Running a received term.** A proof that receives a term needs:

- **an interpreter for terms** in every harness, which is small: the reducer of
  `examples/combinators/proofs` is under a hundred lines in each language;
- **a way to call each `sig_ref`.** Both are supported, in order: a proof that
  has its own proof of the referenced signature uses it; otherwise it calls
  back to the host, which dispatches the call as any other. §7.1 is frozen and
  carries one request and one answer, so callbacks are a new protocol version,
  in which a child may send a request of its own before it answers.

**Recursion over the wire.** The call-graph check of section 3 sees bodies. A term
that arrives at run time has not been seen, so the host checks it when the
call arrives: a term is refused if any signature it references reaches the
receiving signature in the call graph. Proofs outside bodies are not promised
to finish now and are not after this; their callbacks are bounded by budgets
and timeouts, as their calls are.

## 8. Code generation

| Target | `bluebird` |
|---|---|
| Haskell | `(.)`; `flip`, `const`, `id` and `(<*>)` are C, K, I and S: the birds are its prelude |
| TypeScript | `(f, g) => (x) => f(g(x))` |
| Python | `lambda f, g: lambda x: f(g(x))` |
| Rust | closures; a function stored or returned partly applied is `Rc<dyn Fn>`, since a value can be shared |

## 9. Order of work

**Stage one, inside bodies.** No frozen section changes.

1. §6: the three forms and the bird table.
2. Checker: constraint solving with an occurs check; positivity for recursive
   groups; `sig_ref` as a call-graph edge; the cost class of section 4.
3. Effects and cost: rows on function types, performed at `invoke`; the
   cost functor of section 5, with budgets in terms of arguments.
4. Interpreter, with the step meter.
5. Code generation for all four targets.

**Stage two, on the wire.** A protocol version.

1. Terms as values, with the canonical form and address of section 7.
2. A term interpreter in each generated harness.
3. Callbacks in the subprocess protocol, and the arrival check.
4. Conformance vectors and free theorems over function parameters.

## 10. Open questions

- Whether `fold`'s carried value may be a function in stage one at all, or
  whether that waits until the cost rule of section 4 is in.
- The syntax of a budget written in terms of its arguments (section 5): which
  expressions over lengths and argument costs are allowed, and how one is
  compared with another when a refinement must promise no more.
- Whether the bird table is fixed in the protocol, or a universe may name
  shortcuts of its own as derivations from the table, the way `birds.json`
  derives every bird from S and K.
