# Soundness: why a replayed certificate is a proof

This note says exactly what is proven when `python3 python/replay.py cert.json` prints
`PROVEN`, why, and what you have to trust for that conclusion. It then covers the weaker
guarantees of the other parts of the project.

## 1. The statement

A certificate contains

- `vars`: variable names `x_1, ..., x_n`;
- `box`: for each variable a pair of rational numbers `lo_i <= hi_i`;
- `conds`: a list of *entries*; an entry is a condition or a list of alternative conditions;
- `tree` and optionally `leaf_tests`: the proof.

A condition is `a < b`, `a <= b`, `a > b`, `a >= b`, or a bare expression `e` (meaning
`e < 0`), where `a`, `b`, `e` are built from the variables and decimal constants with
`+ - * /`, parentheses, unary minus and powers with a literal non-negative integer exponent.
Constants denote exact rationals: `0.1` is 1/10 and `1/3` is one third.

**Theorem checked by the replay.** For every real point `x` with `lo_i <= x_i <= hi_i` for all
`i`, and for every entry of `conds`, at least one alternative of that entry is *defined and
true* at `x`.

"Defined" means that no division by zero occurs when the expression is evaluated at `x`. An
expression that is undefined somewhere in the box is never accepted on a region containing
such a point, by either test below. The replay prints the statement it has checked; reading it
is part of checking the proof. Note the grammar: `-x^2` is `-(x^2)`, `a/b*c` is `(a/b)*c`, and
there is no implicit multiplication.

Every condition is first normalised to `e < 0` or `e <= 0` (`a < b` becomes `a - b < 0`,
`a > b` becomes `b - a < 0`).

## 2. Exact interval arithmetic

In the replay an interval is a pair of `fractions.Fraction` values and all arithmetic is exact.
For intervals `A = [a0, a1]` and `B = [b0, b1]`:

- `A + B = [a0 + b0, a1 + b1]`, `A - B = [a0 - b1, a1 - b0]`, `-A = [-a1, -a0]`;
- `A * B` = [min, max] of the four endpoint products (computed by a case split on signs);
- `A / B` = [min, max] of the four endpoint quotients, and *undefined* if `b0 <= 0 <= b1`;
- `A^n`: `[1, 1]` for `n = 0`; `[a0^n, a1^n]` for odd `n` or `a0 >= 0`; `[a1^n, a0^n]` for even
  `n` and `a1 <= 0`; `[0, max(a0^n, a1^n)]` otherwise.

**Inclusion lemma.** If `e` is an expression and `X` a box such that the interval evaluation
`E(X)` is defined, then `e` is defined at every point `x` of `X` and `e(x)` lies in `E(X)`.

This is the fundamental theorem of interval arithmetic, by induction on `e`. Each rule above
returns the exact range of the operation over the operand intervals (the functions involved
are monotone in each argument on the relevant pieces), and a division is defined only if its
divisor interval excludes zero, hence the divisor is nonzero at every point.

## 3. The two leaf tests

Let `X` be a box and `e <| 0` a normalised condition (`<|` is `<` or `<=`).

**Test 0 (natural extension).** Accept if `E(X)` is defined and its upper endpoint is `<| 0`.
By the inclusion lemma `e` is defined on `X` and `e(x) <| 0` for all `x` in `X`.

**Test 1 (mean value form with monotonicity).** Let `g_i` be the symbolic partial derivative of
`e` with respect to `x_i`, built by the usual rules for sums, products, quotients and powers
(`diff` in `replay.py`). Simplifications are applied only to the integer constants 0 and 1 that
differentiation itself produces. The test proceeds as follows.

1. Evaluate `E(X)`. If it is undefined, reject. Otherwise every divisor occurring in `e` is
   nonzero on `X`, so `e` is a rational function without poles on `X`: it is continuously
   differentiable there and `g_i` is its partial derivative.
2. Set `F = X`. Repeat: for every coordinate `i` in which `F` has positive width, compute
   `G_i`, the interval evaluation of `g_i` on `F` (reject if undefined). If the lower endpoint
   of `G_i` is positive, replace the `i`-th interval of `F` by its upper endpoint; if the upper
   endpoint of `G_i` is negative, replace it by its lower endpoint. Stop when nothing changes.
3. Let `c` be the point with `c_i` the midpoint of the `i`-th interval of `F` (for the
   collapsed coordinates this is the chosen endpoint). Let `r_i` be the half-width of `F` in
   coordinate `i`. Accept if

   `sup E({c}) + sum_i max(|G_i lower|, |G_i upper|) * r_i  <|  0`,

   where the sum runs over the coordinates of positive width and `G_i` is from the last round.

*Why this is sound.* In step 2, if `g_i > 0` on all of `F` then, for fixed other coordinates,
`e` is increasing in `x_i` along `F`, so every value of `e` on `F` is at most a value on the
face of `F` with `x_i` at its upper endpoint. The same holds with "decreasing" and the lower
endpoint. By induction over the rounds, for every `x` in `X` there is a point `y` in the final
`F` with `e(x) <= e(y)`. In step 3, `F` is convex and `e` is continuously differentiable on it,
so the mean value theorem along the segment from `c` to `y` gives a point `z` in `F` with
`e(y) = e(c) + sum_i g_i(z) (y_i - c_i)`. Here `g_i(z)` lies in `G_i` by the inclusion lemma
and `|y_i - c_i| <= r_i`, so `e(y)` is at most the left-hand side of the acceptance condition.
Hence `e(x) <| 0` on all of `X`.

Step 1 is not redundant. The derivative of `(1/x)^0` is the constant 0, so the gradient alone
would not notice that the expression is undefined at `x = 0`. A pre-release version of this
project lacked step 1 and accepted `(1/x)^0 - 2 < 0` on `[-1, 3]`; `tests/agreement.rs` keeps
that case as a test.

## 4. The tree

`tree` is read left to right against a stack that initially holds the root box.

- A base-36 digit `k` pops a box, requires `k < n` and that the box has positive width in
  coordinate `k`, and pushes its two halves `[lo, m]` and `[m, hi]`, `m = (lo + hi) / 2`.
- `L` pops a box `X` (a leaf). For every entry, the next digit `d` of `leaf_tests` (0 if absent)
  selects alternative `d // 2`, which must exist, and test `d % 2`; that test must accept the
  alternative on `X`.

The replay requires that the string ends exactly when the stack is empty, and that
`leaf_tests` has exactly one digit per leaf and entry.

The two halves of a box cover it. By induction the leaves cover the root box. On each leaf
every entry has an alternative that is defined and true on the whole leaf. This proves the
theorem of section 1.

Nothing else in the certificate is used. In particular the replay takes no number from the
certificate on faith: the tree only says where to cut, and `leaf_tests` only says which test
to try.

## 5. What you trust when you replay

In the default (exact) mode:

1. **The Python interpreter**: arbitrary-precision integers, the `fractions` module, `re`
   (tokenising) and `json` (reading the file).
2. **`python/replay.py`**: about 300 lines on the exact path (tokeniser, parser, `diff`,
   `ieval`, `mean_value_upper`, `check_clause`, `replay`). It is short enough to read. It has
   been tested (section 8) but **not formally verified**.
3. **The mathematics of sections 2 to 4.**
4. **Your reading of the statement** that the script prints.

You do not need to trust the Rust code, the search strategy, the number of threads, the
compiler or the optimiser, or any floating-point arithmetic. The prover could be wrong in
arbitrary ways and the worst outcome is a certificate that the replay rejects.

With `--fast`, each leaf test is first attempted in outward-rounded double arithmetic and
repeated exactly only if that attempt does not succeed. This adds to the trusted base:
IEEE 754 binary64 arithmetic with rounding to nearest for `+ - * /` in the Python interpreter
(the script checks a few identities at start-up and switches the filter off if they fail),
`math.nextafter`, and about 130 further lines of `replay.py`. The argument is the one of
section 6.

## 6. Outward rounding in the Rust library

`outward::Interval` has `f64` endpoints. For an operation whose exact result is `r`, the
library computes `fl(r)` in the default rounding mode and returns `next_down(fl(r))` as a
lower bound or `next_up(fl(r))` as an upper bound.

*Why this is a bound.* IEEE 754 requires `+ - * /` and `sqrt` to be correctly rounded:
`fl(r)` is a double nearest to `r`. Hence no double lies strictly between `r` and `fl(r)`, and
the neighbouring doubles of `fl(r)` enclose `r`. This holds for subnormal results as well.

Special cases:

- **Overflow.** If `fl(r) = +inf` then `r > f64::MAX`, and `next_down(+inf) = f64::MAX` is a
  valid lower bound while `+inf` is a valid upper bound. Symmetrically for `-inf`.
- **Exact zeros.** If an operand of a product is exactly zero the result is exactly zero and
  is not widened; likewise `x + 0 = x` and `0 / y = 0`. An infinite endpoint means "unbounded",
  never a number, so `0 * inf = 0`.
- **Undefined operations** give the poison value `[NaN, NaN]`. It propagates, and every
  comparison with it is false, so no test can accept it.
- **Constants.** A decimal literal is parsed by Rust's `str::parse::<f64>`, which is correctly
  rounded. If the decimal value is exactly that double (decided in integer arithmetic) the
  constant is a point; otherwise it is the interval between the double's two neighbours.
- **Boxes.** Endpoints must be dyadic rationals that are exactly doubles, and boxes are split
  only where the midpoint is exactly representable. The boxes are thus the same sets of reals
  as in the exact replay.

*Assumptions.* `f64` arithmetic follows IEEE 754 with rounding to nearest and no excess
precision. Rust guarantees this on targets with SSE2 or an equivalent (x86-64, AArch64, and
others); 32-bit x86 targets that compute in the x87 registers are **not** supported. The
library never changes the rounding mode and contains no `unsafe` code.

`Interval::exp_libm` and `Interval::ln_libm` are outside this argument: they widen the
platform's `exp` and `ln` by four ulps and are sound only if those functions are accurate to
that degree. They are not used by the prover, the expression language or any certificate.

The Rust replay (`outward verify`, `bnb::replay`) runs the algorithm of sections 3 and 4 with
these intervals. It is rigorous under the assumptions above, but it shares its code with the
prover, so it is a convenience and not an independent check.

**Why the prover's certificates replay.** The Rust enclosures contain the exact intervals of
section 2 (same tree, same rules, wider endpoints), so a leaf accepted in Rust is accepted in
exact arithmetic. This is a completeness property of the pair of programs; soundness does not
depend on it.

## 7. Weak-focus certificates

`python/focus_template.py` is a different kind of certificate: a script that recomputes
everything itself. Its interval type has `Fraction` endpoints and rounds outward to a fixed
denominator `10^90` after each operation (to keep the numbers from growing), which preserves
inclusion. It checks:

1. enclosures of the focal values `eta_1 .. eta_K` and of their derivatives with respect to
   the unknown coefficients on a box `B`, by forward-mode differentiation in interval
   arithmetic;
2. Krawczyk's test: with `m` the centre of `B`, `Y` an approximate inverse of the Jacobian and
   `J` the interval Jacobian on `B`, the set `m - Y f(m) + (I - Y J)(B - m)` lies in the
   interior of `B`. By Krawczyk's theorem `f = (eta_1 .. eta_{K-1})` then has exactly one zero
   in `B` and its Jacobian is nonsingular on `B`. `Y` is obtained in floating point and then
   rounded to rationals; the conclusion holds for any matrix `Y` that passes the test;
3. the enclosure of `eta_K` on `B` excludes zero;
4. problem-specific conditions on `B`.

What is trusted beyond section 5, items 1 and 3:

- that the recursion in `focal` computes the focal values of the field as defined in the
  header of `src/focal.rs`. This is an implementation of Lyapunov's classical method. It is
  tested against the closed formula for the first focal value, against centres (Hamiltonian
  and reversible systems, where all focal values vanish) and against the independent Rust
  implementation, but its derivation is not machine-checked;
- that the problem file describes the system you care about;
- any conclusion drawn *from* the existence of the weak focus, such as a number of limit
  cycles, which is a theorem to be cited or proven separately.

## 8. How this is tested

- `tests/soundness.rs`: interval sums, differences, products and quotients against exact
  results (error-free transformations), powers, expression ranges, derivative enclosures and
  accepted leaves against double-double evaluation at sample points.
- `tests/agreement.rs` with `tests/python/`: the Rust and Python parsers agree on accepted and
  rejected inputs, trees and derivative trees; exact Python values lie inside the Rust
  enclosures; the Python float filter is bit-identical to the Rust intervals; certificates
  written by the prover replay; sixteen kinds of tampered certificates and several false or
  undefined statements are rejected by both replays; the weak-focus template certifies a small
  problem and fails closed on a perturbed one.
- `cli/tests/cli.rs`: the same through the command-line tool, and the order-13 certificate.

Tests show the presence of care, not the absence of bugs. If you find a statement that
replays and is false, that is the most valuable bug report this project can receive.
