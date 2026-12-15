# Changelog

All notable changes to this project are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and the project aims to follow
[Semantic Versioning](https://semver.org/spec/v2.0.0.html); before 1.0 the API may change in
minor versions.

## [0.1.0] - unreleased

First public version, extracted from a private research code base.

### Added

- `Interval`: outward-rounded `f64` interval arithmetic with exact zeros, overflow handling
  and poison for undefined operations.
- `expr`: the expression language with exact decimal literals, dyadic box endpoints, symbolic
  derivatives and interval evaluation.
- `bnb`: the branch-and-bound prover with the natural and mean value leaf tests, alternatives,
  non-strict conditions, deterministic multithreading and rigorous counterexamples; a replay
  in double intervals.
- `certificate`: `Statement` and `Certificate`, with JSON output.
- `DD` (double-double numbers), `Ad` (forward-mode differentiation), the `Real` trait,
  `focal::focal_values` and `linalg::solve`.
- The `outward` command-line tool: `prove`, `verify`, `assemble`.
- `python/replay.py`, the exact rational replay with an optional float filter, and
  `python/focus_template.py`, the Krawczyk certificate template for weak foci.
- Examples: `intervals`, `motzkin`, `order13_focus` and the order-13 certificate problem.
- `docs/SOUNDNESS.md`.

### Fixed during preparation of the release

- The mean value test now requires the expression itself to be defined on the whole leaf.
  Before, an expression such as `(1/x)^0 - 2`, whose symbolic derivative is identically zero,
  could be accepted on a box containing `x = 0`, where it is undefined. The check was added to
  the Rust prover and to both paths of `python/replay.py`; statements built from polynomials,
  or from rational functions without a `^0` around a division, were not affected.
- `expr::literal` rejects anything that is not an unsigned decimal literal (it used to pass
  strings such as `inf` to the float parser).

### Changed relative to the private code base

- The mean value test and smear splitting are the default; `Options::natural()` and
  `--natural` select plain interval evaluation.
- The weak-focus template prints `{"certified": true, "weak_focus_order": K}` as its result.
- `Interval::exp` and `Interval::ln` are named `exp_libm` and `ln_libm`, to make their weaker
  guarantee visible.
