# outward

**Rigorous numerics whose proofs you can replay.**

`outward` is a small Rust library and command-line tool for computer-assisted proofs about real
numbers. It proves polynomial and rational inequalities on boxes by interval branch-and-bound,
and every proof it finds is written out as a certificate: a short text file that a standalone,
dependency-free Python script re-checks in exact rational arithmetic, usually in well under a
second. You do not have to trust the prover, the compiler or floating point; you only have to
trust a few hundred lines of Python and the integers. Around that core it ships the pieces used
to *find* things worth proving: outward-rounded interval arithmetic, double-double numbers,
forward-mode derivatives, and focal values of planar vector fields with Krawczyk-test
certificate templates.

The library uses only `std`, has no `unsafe` code, and builds in a couple of seconds.

## Quick start

Requirements: Rust 1.86 or later, and Python 3.9 or later for the replay (tested with 3.11 to 3.13).

```console
$ git clone https://github.com/chambersmason/outward && cd outward
$ cargo install --path cli          # installs the `outward` binary
```

State what you want to prove. The Motzkin polynomial is non-negative but not a sum of squares;
shifted up by 1/100 it is positive on the box `[-2, 2]^2`:

```console
$ cat examples/specs/motzkin.json
{
  "vars": ["x", "y"],
  "box": [["-2", "2"], ["-2", "2"]],
  "conds": ["x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100 > 0"]
}
```

Prove it. The result is a certificate of 3.5 KB:

```console
$ outward prove examples/specs/motzkin.json motzkin.cert.json
PROVEN with 1136 leaves in 0.00 s (1064 by the mean value test, depth 16)
certificate written to motzkin.cert.json (3553 bytes)
```

Replay the certificate in exact rational arithmetic. This step needs nothing from this
repository except the one file `python/replay.py`:

```console
$ python3 python/replay.py motzkin.cert.json
motzkin.cert.json: PROVEN, replayed 1136 leaves in 0.13 s (exact rational arithmetic)
  for all x in [-2, 2], y in [-2, 2]:
    x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100 > 0
```

A false statement gets a rigorous counterexample instead, and a statement the prover cannot
decide ends with "GAVE UP"; neither produces a certificate.

```console
$ echo '{"vars": ["x"], "box": [["-2", "2"]], "conds": ["x^2 < 1"]}' > false.json
$ outward prove false.json out.json
COUNTEREXAMPLE (rigorous): a condition fails at x = -1.5
```

The same from Rust:

```rust
use outward::bnb::{Options, Outcome};
use outward::certificate::Statement;

let statement = Statement::new(
    &["x", "y"],
    &[("-2", "2"), ("-2", "2")],
    &[&["x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100 > 0"]],
)?;
if let Outcome::Proven(proof) = statement.prove(&Options::default())? {
    let json = statement.certificate(&proof).to_json();
    std::fs::write("motzkin.cert.json", json).map_err(|e| e.to_string())?;
}
```

## Features

- **Interval arithmetic** (`outward::Interval`): `f64` endpoints, outward rounding by one ulp per
  operation, exact zeros kept exact, overflow handled, undefined operations (division by an
  interval containing zero) turned into a poison value from which nothing can be concluded.
- **Expression language** (`outward::expr`): `+ - * /`, integer powers, decimal and rational
  constants that mean what they say (`0.1` is the real number 1/10, not the nearest double),
  symbolic derivatives. A Python parser of the same grammar is tested to build the same trees.
- **Branch-and-bound prover** (`outward::bnb`, `outward prove`): conjunctions of inequalities,
  alternatives ("outside this region, *or* the inequality holds"), strict and non-strict
  relations, a first-order mean value test with monotonicity, deterministic multithreading
  (the certificate does not depend on the number of threads), rigorous counterexamples.
- **Certificates** (`outward::certificate`, `python/replay.py`): split trees in a compact text
  format, replayed in exact rational arithmetic, or about three times faster with an optional
  outward-rounded float filter.
- **Double-double numbers** (`outward::DD`) and **forward-mode differentiation**
  (`outward::Ad`), generic over a small `Real` trait, so `Ad<DD, N>` gives 30-digit Jacobians.
- **Focal values** (`outward::focal`): Lyapunov quantities of planar polynomial vector fields at
  a weak focus, in any `Real` scalar.
- **Weak-focus certificates** (`python/focus_template.py`, `outward assemble`): a Krawczyk test
  in exact rational interval arithmetic that proves the existence of a weak focus of given
  order near a numerically found one.

## Benchmarks

Leaf counts are deterministic. Times are from one core of a small cloud VM and only indicate
orders of magnitude. "Natural" is plain interval evaluation on every leaf (`--natural`); "mean
value" is the default.

| statement (`> 0` on the box) | natural: leaves, search | mean value: leaves, search | exact replay / `--fast` | certificate |
|---|---|---|---|---|
| Motzkin + 1/100 on `[-2,2]^2` | 80,948, 0.03 s | 1,136, < 0.01 s | 0.13 s / 0.06 s | 162 KB → 3.6 KB |
| `x^4+y^4+z^4-3xyz+x^2y^2/8+3/10` on `[-2,2]^3` | 144,044, 0.06 s | 1,080, < 0.01 s | 0.14 s / 0.06 s | 288 KB → 3.4 KB |
| `(x^2+y^2+z^2+w^2)^2-2(x^2y^2+z^2w^2)-xyzw+(x+y+z+w)/20+1/40` on `[-1,1]^4` | 17,283,054, 11 s | 10,803, 0.05 s | 3.2 s / 1.2 s | 35 MB → 33 KB |
| `a^4+b^4+c^4+d^4-4abcd+1/100` on `[0,1]^4` | gave up at 2,000,000 | 4,393, 0.01 s | 0.50 s / 0.21 s | 13 KB |

`cargo run --release --example motzkin` reproduces the first row and writes both certificates.
The exact replay of the 80,948-leaf natural certificate takes about 2 seconds.

## Examples

| | |
|---|---|
| `cargo run --example intervals` | a tour of intervals, exact literals, double-double numbers and derivatives |
| `cargo run --release --example motzkin` | the Motzkin benchmark, natural extension against the mean value test |
| `cargo run --release --example order13_focus` | Newton's method in double-double arithmetic for a cubic weak focus of order 13 |
| `outward assemble python/focus_template.py examples/order13/problem.py target/order13` | the exact Krawczyk certificate for that focus (about 10 s) |

`examples/specs/region.json` shows alternatives, a non-strict condition on a boundary and a
rational function.

## How it compares with existing tools

`outward` is small and narrow. The tools below are mature, and for most tasks one of them is the
better choice; the niche here is a self-contained prover whose output is a certificate that is
cheap to check independently.

- **Interval libraries** such as [inari](https://crates.io/crates/inari) (Rust),
  Boost.Interval, MPFI or IntervalArithmetic.jl implement the IEEE 1788 model or large parts of
  it, with directed rounding and elementary functions. `outward::Interval` is simpler: it
  widens round-to-nearest results by one ulp, so its intervals are up to one ulp wider per
  operation, it has no rigorous `exp`, `log` or trigonometric functions, and it makes no claim
  of IEEE 1788 conformance. In exchange it needs no rounding-mode control, no `unsafe` and no
  dependencies.
- **[Arb / FLINT](https://flintlib.org)** provides arbitrary-precision ball arithmetic with a
  very large library of special functions, polynomials and linear algebra. `outward` has double
  precision intervals only. If you need more than about 15 digits in an enclosure, or
  transcendental functions, use Arb.
- **[CAPD](http://capd.ii.uj.edu.pl)** is a library for rigorous integration of differential
  equations and for computer-assisted proofs in dynamics (Poincaré maps, invariant sets).
  `outward` does not integrate differential equations. Its dynamical-systems part is limited to
  one local computation, focal values at an equilibrium.
- **Provers with formal guarantees.** The `interval` tactic of Coq (Coq.Interval), the
  nonlinear inequality verifier of the Flyspeck project in HOL Light, PVS strategies based on
  interval and Bernstein methods, and similar tools produce proofs checked by a proof
  assistant's kernel. A replayed `outward` certificate is *not* a formal proof: the checker is
  an ordinary Python script that has been tested but not verified (see
  [docs/SOUNDNESS.md](docs/SOUNDNESS.md)). The trade is convenience and speed against the
  strength of the guarantee.
- **Other automatic provers.** [dReal](https://dreal.github.io) decides formulas over the reals
  with transcendental functions up to a tolerance (delta-completeness); MetiTarski targets
  inequalities with special functions; sum-of-squares solvers produce algebraic certificates
  when the polynomial admits one. `outward` handles only polynomial and rational functions on
  boxes, by bisection, which scales poorly with dimension; its certificates are large compared
  with a sum-of-squares identity when one exists.

## Results obtained with it

The engine was written for, and used in, the computer-assisted proofs collected at
<https://masonchambers.com/proofs>. The one reproduced in this repository is:

- a real planar cubic system with a weak focus of order 13 whose first twelve focal values have
  independent differentials. By the standard bifurcation argument this gives 13 small-amplitude
  limit cycles and the lower bound 13 for the local cyclicity of cubic systems; the best
  published lower bound we are aware of is 12. A companion certificate on the proofs page does
  the same for cubic Kolmogorov systems with order 8.

**These results have not been peer reviewed.** What the certificate in `examples/order13`
establishes by exact computation is stated precisely in its header: a unique common zero of
`eta_1 .. eta_12` in an explicit box of radius 1e-30, a nonsingular Jacobian there, and
`eta_13 != 0` on the box. The step from there to the number of limit cycles is a mathematical
argument made in the accompanying paper, not something this software checks, and the claim that
the implemented recursion computes the focal values rests on the tests in this repository and
on review. Reports of errors are very welcome.

## Design notes on soundness

The short version; [docs/SOUNDNESS.md](docs/SOUNDNESS.md) has the full argument.

- **Outward rounding.** Every interval endpoint is computed in round-to-nearest and then moved
  one ulp outward with `f64::next_down` / `next_up`. A correctly rounded result is within half
  an ulp of the exact one, so the moved endpoint is a true bound. This relies on IEEE 754
  arithmetic for `+ - * /` and `sqrt`, which Rust provides on all mainstream targets.
- **Exact statements.** Box endpoints must be dyadic rationals that are exactly doubles
  (anything else is rejected, never rounded), and the prover bisects only at exactly
  representable midpoints. The boxes of a certificate are therefore the same sets of real
  numbers in the prover and in the replay. Decimal constants are enclosed, not rounded.
- **What is trusted when you replay.** The Python interpreter's integers and `fractions`
  module, the roughly 300 lines of `python/replay.py` on the exact path, and your reading of
  the statement, which the script prints back. *Not* trusted: the Rust prover, the search
  heuristics, threads, the compiler, and (in the default mode) floating point.
- **What the replay checks.** That the split tree is well formed and its leaves cover the box,
  and that on every leaf each condition is proven by one of two tests, redone from scratch in
  exact arithmetic: interval evaluation, or the mean value form with monotonicity. The
  certificate only says where to split and which test to use; it contains no numbers that the
  replay takes on faith.
- **Fail closed.** Division by an interval containing zero proves nothing. A leaf that cannot
  be decided makes the prover give up, and a certificate template whose tests fail prints no
  result.
- **Tested against each other.** The Rust and Python parsers are compared on a fixture of
  more than 130 inputs, including derivative trees and bit-identical float enclosures;
  tampered certificates must be rejected by both replays; interval operations are checked
  against exact results obtained by error-free transformations.

## Limitations

- Expressions are polynomials and rational functions. There is no `exp`, `log`, `sqrt` or
  trigonometry in the expression language or the replay. (`Interval::sqrt` is rigorous;
  `exp_libm` and `ln_libm` rely on the accuracy of the platform math library and say so.)
- Double precision only. An inequality whose margin is close to rounding error cannot be
  proven, and neither can one that holds with equality at an interior point.
- Bisection is exponential in the dimension. Two to five variables are comfortable; the format
  allows 36.
- The mean value test is first order. There are no Taylor models, affine forms or Bernstein
  expansions.
- The replay script is tested, not formally verified.
- `DD`, `Ad`, `focal` and `linalg` are floating-point code: precise, not rigorous. Statements
  about focal values are proven only by the Python certificate template, which is pure Python
  with big rationals and takes seconds to minutes.
- Errors are reported as `String`s, and the API may change before 1.0.
- Expression trees are walked recursively; very long expressions need a large stack (the
  command-line tool arranges this itself).

## Repository layout

```
src/            the library: interval, expr, bnb, certificate, dd, ad, focal, linalg
cli/            the `outward` binary (crate `outward-cli`): prove, verify, assemble
python/         replay.py (exact certificate replay), focus_template.py (Krawczyk certificates)
examples/       intervals, motzkin, order13_focus; specs/ and order13/problem.py
tests/          parser agreement, prove/replay round trips, property tests
docs/           SOUNDNESS.md
```

## Citation

```bibtex
@software{chambers_outward_2026,
  author  = {Chambers, Mason},
  title   = {outward: rigorous interval computation with replayable certificates},
  year    = {2026},
  version = {0.1.0},
  url     = {https://github.com/chambersmason/outward}
}
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or
[MIT license](LICENSE-MIT) at your option. Unless you explicitly state otherwise, any
contribution intentionally submitted for inclusion in this work by you, as defined in the
Apache-2.0 license, shall be dual licensed as above, without any additional terms or
conditions.
