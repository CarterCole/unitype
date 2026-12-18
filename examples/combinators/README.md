# combinators

The combinator birds as unitype propositions, and a test that builds each one
from S and K.

- `universes/combinators.json` declares 24 birds, each as the principal type of
  its lambda term, with all its arguments at once: `combinators::bluebird<X, Y,
  R>(a: (Y) -> R, b: (X) -> Y, c: X) -> R`. The mockingbird, Ω and the sage bird
  Y have no simple type, so they have no signature here.
- `combinators::identity`, `kestrel` and `kite` take no function, so they have
  proofs, in Python, Node and Rust, and conform holds them to their free
  theorems. Those theorems leave each of the three exactly one total proof.
- `combinator_test::explain` checks every bird as a term, the untyped ones
  included. `proofs/birds.json` derives each bird from S, K and the birds above
  it. A proof unfolds the derivation to S and K, applies it to fresh variables,
  reduces it in normal order, and compares the normal form with the bird's
  equation. The Church–Rosser theorem means a term has at most one normal form,
  so that comparison is exact. Ω and Y reach none within the 1000-contraction
  limit.

```bash
cargo run -p unitype-cli -- --project examples/combinators gen
```

```bash
cargo build --release --manifest-path examples/combinators/rust/Cargo.toml
```

```bash
cargo run -p unitype-cli -- --project examples/combinators conform
```

```bash
cargo run -p unitype-cli -- --project examples/combinators run combinator_test::explain --args '["psi"]'
```
