//! Rigorous interval arithmetic on doubles with outward rounding.
//!
//! An [`Interval`] `[lo, hi]` stands for the set of real numbers `x` with `lo <= x <= hi`. Every
//! operation returns an interval that contains the exact result for every choice of real numbers
//! in the operands: that is the *inclusion property*, and it is what makes a computation with
//! intervals a proof about real numbers.
//!
//! # How rounding is handled
//!
//! Each endpoint is computed in the default rounding mode (to nearest) and then moved outward by
//! one unit in the last place with [`f64::next_down`] / [`f64::next_up`]. A correctly rounded
//! result is within half an ulp of the exact one, so the widened endpoint is a true bound. This
//! costs up to one ulp of width per operation compared with directed rounding, and in exchange
//! needs no access to the floating-point control register, no `unsafe`, and works on every
//! target where `f64` arithmetic is IEEE 754 (see `docs/SOUNDNESS.md` for the precise
//! assumptions).
//!
//! Three refinements:
//!
//! * **Exact zeros stay exact.** `0 * y = 0`, `x + 0 = x` and `0 / y = 0` are not widened. This
//!   keeps statements such as `eps * g <= 0` provable on the boundary `eps = 0`.
//! * **Overflow.** A lower endpoint that overflows to `+inf` becomes `f64::MAX`, an upper endpoint
//!   that overflows to `-inf` becomes `f64::MIN`; the exact value is finite, so these are bounds.
//!   An infinite endpoint always means "unbounded on that side", so `0 * inf = 0`.
//! * **Undefined operations are poison.** Division by an interval containing zero, the logarithm
//!   of a non-positive number and the square root of a negative number return [`Interval::NAI`]
//!   ("not an interval", `[NaN, NaN]`). Poison propagates through every operation and every
//!   comparison with it is false, so nothing can be proven from it.
//!
//! ```
//! use outward::Interval;
//! let third = Interval::point(1.0) / Interval::point(3.0);
//! assert!(third.lo < third.hi);                       // 1/3 is not a double
//! assert!((third * Interval::point(3.0)).contains(1.0));
//! assert!((Interval::point(1.0) / Interval::new(-1.0, 1.0)).is_nai());
//! ```

use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// A closed interval `[lo, hi]` of real numbers with double endpoints.
///
/// The fields are public. An interval with `lo > hi` or a NaN endpoint is treated as poison by
/// every operation (see [`Interval::is_nai`]).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Interval {
    /// Lower endpoint (may be `-inf`: unbounded below).
    pub lo: f64,
    /// Upper endpoint (may be `+inf`: unbounded above).
    pub hi: f64,
}

// next_down(+inf) = MAX, next_down(-inf) = -inf, next_down(NaN) = NaN: exactly the outward
// rounding we need, including the overflow rule.
#[inline]
fn dn(x: f64) -> f64 {
    x.next_down()
}
#[inline]
fn up(x: f64) -> f64 {
    x.next_up()
}

// Endpoint operations rounded down / up. A zero operand makes the result exact (0 * y = 0 also
// for y = inf, since an infinite endpoint bounds finite reals; x + 0 = x; 0 / y = 0), so it is
// not widened. The float filter of python/replay.py does the same, bit for bit.
#[inline]
fn mul_dn(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 {
        0.0
    } else {
        dn(a * b)
    }
}
#[inline]
fn mul_up(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 {
        0.0
    } else {
        up(a * b)
    }
}
#[inline]
fn add_dn(a: f64, b: f64) -> f64 {
    if a == 0.0 {
        b
    } else if b == 0.0 {
        a
    } else {
        dn(a + b)
    }
}
#[inline]
fn add_up(a: f64, b: f64) -> f64 {
    if a == 0.0 {
        b
    } else if b == 0.0 {
        a
    } else {
        up(a + b)
    }
}
#[inline]
fn div_dn(a: f64, b: f64) -> f64 {
    if a == 0.0 {
        0.0
    } else {
        dn(a / b)
    }
}
#[inline]
fn div_up(a: f64, b: f64) -> f64 {
    if a == 0.0 {
        0.0
    } else {
        up(a / b)
    }
}
#[inline]
fn min4(p: [f64; 4]) -> f64 {
    let mut m = p[0];
    for &x in &p[1..] {
        if x < m {
            m = x;
        }
    }
    m
}
#[inline]
fn max4(p: [f64; 4]) -> f64 {
    let mut m = p[0];
    for &x in &p[1..] {
        if x > m {
            m = x;
        }
    }
    m
}

impl Interval {
    /// The poison value "not an interval": the result of an undefined operation.
    pub const NAI: Interval = Interval {
        lo: f64::NAN,
        hi: f64::NAN,
    };
    /// The whole real line.
    pub const ENTIRE: Interval = Interval {
        lo: f64::NEG_INFINITY,
        hi: f64::INFINITY,
    };
    /// The point interval `[0, 0]`.
    pub const ZERO: Interval = Interval { lo: 0.0, hi: 0.0 };

    /// The interval `[lo, hi]`. The endpoints are taken as they are (no widening): they are exact
    /// doubles. If `lo > hi` or an endpoint is NaN the result is poison.
    #[inline]
    pub const fn new(lo: f64, hi: f64) -> Interval {
        Interval { lo, hi }
    }

    /// The point interval `[x, x]` for a double `x`, which is an exact real number.
    ///
    /// Note that `Interval::point(0.1)` is the double nearest to 1/10, not the real number 1/10.
    /// For decimal constants use [`expr::literal`](crate::expr::literal), which returns an
    /// enclosure of the decimal value.
    #[inline]
    pub const fn point(x: f64) -> Interval {
        Interval { lo: x, hi: x }
    }

    /// True for the poison value and for any malformed interval (a NaN endpoint or `lo > hi`).
    #[inline]
    #[allow(clippy::neg_cmp_op_on_partial_ord)] // the negated comparison is what catches NaN
    pub fn is_nai(&self) -> bool {
        !(self.lo <= self.hi)
    }

    /// True if this is exactly `[0, 0]`.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.lo == 0.0 && self.hi == 0.0
    }

    /// An approximate midpoint (rounded; always finite for finite endpoints).
    pub fn mid(&self) -> f64 {
        0.5 * self.lo + 0.5 * self.hi
    }

    /// The midpoint, but only if it is exactly representable and strictly inside `(lo, hi)`.
    ///
    /// The branch-and-bound prover splits boxes only at exact midpoints, so that the boxes of a
    /// certificate are the same sets of real numbers here and in the exact rational replay.
    pub fn mid_exact(&self) -> Option<f64> {
        let (a, b) = (0.5 * self.lo, 0.5 * self.hi);
        if !(a.is_finite() && b.is_finite()) {
            return None;
        }
        // halving is exact unless the result is subnormal
        if (a != 0.0 && a.abs() < f64::MIN_POSITIVE) || (b != 0.0 && b.abs() < f64::MIN_POSITIVE) {
            return None;
        }
        // two_sum: s + err = a + b exactly
        let s = a + b;
        let bb = s - a;
        let err = (a - (s - bb)) + (b - bb);
        if err == 0.0 && s.is_finite() && self.lo < s && s < self.hi {
            Some(s)
        } else {
            None
        }
    }

    /// An approximate width `hi - lo` (rounded to nearest; for display and heuristics, not for
    /// proofs).
    pub fn width(&self) -> f64 {
        self.hi - self.lo
    }

    /// The magnitude: the largest absolute value of a point of the interval.
    pub fn mag(&self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }

    /// True if the double `x` lies in the interval.
    pub fn contains(&self, x: f64) -> bool {
        self.lo <= x && x <= self.hi
    }

    /// True if this interval is a subset of `o`.
    pub fn subset_of(&self, o: &Interval) -> bool {
        o.lo <= self.lo && self.hi <= o.hi
    }

    /// True if every point of the interval is `< 0` (false for poison).
    #[inline]
    pub fn is_negative(&self) -> bool {
        self.hi < 0.0
    }

    /// True if every point of the interval is `> 0` (false for poison).
    #[inline]
    pub fn is_positive(&self) -> bool {
        self.lo > 0.0
    }

    /// Enclosure of `x^n` for a single double `x`, by binary exponentiation in interval
    /// arithmetic.
    #[inline]
    fn pow_point(x: f64, n: u32) -> Interval {
        // n = 2, 3, 4 written out (identical to what the loop below computes)
        if (2..=4).contains(&n) {
            let sq = if x == 0.0 {
                Interval::ZERO
            } else {
                let p = x * x;
                Interval::new(dn(p), up(p))
            };
            return match n {
                2 => sq,
                3 => Interval::point(x) * sq,
                _ => sq * sq,
            };
        }
        let (mut r, mut b, mut k): (Option<Interval>, Interval, u32) =
            (None, Interval::point(x), n);
        loop {
            if k & 1 == 1 {
                r = Some(match r {
                    None => b,
                    Some(r) => r * b,
                });
            }
            k >>= 1;
            if k == 0 {
                break;
            }
            b = b * b;
        }
        r.unwrap_or(Interval::point(1.0))
    }

    /// The power `x^n` for an integer `n >= 0`, with `x^0 = 1`.
    ///
    /// Uses the monotonicity of the power function, so the result is tight up to rounding. In
    /// particular an even power of an interval containing zero has lower endpoint 0, which
    /// repeated multiplication would not give.
    pub fn powi(self, n: u32) -> Interval {
        if self.is_nai() {
            return Interval::NAI;
        }
        if n == 0 {
            return Interval::point(1.0);
        }
        if n == 1 {
            return self;
        }
        if self.lo == self.hi {
            let r = Interval::pow_point(self.lo, n);
            return if n % 2 == 0 {
                Interval::new(r.lo.max(0.0), r.hi)
            } else {
                r
            };
        }
        let (pl, ph) = (
            Interval::pow_point(self.lo, n),
            Interval::pow_point(self.hi, n),
        );
        if n % 2 == 1 {
            return Interval::new(pl.lo, ph.hi);
        }
        if self.lo >= 0.0 {
            Interval::new(pl.lo.max(0.0), ph.hi)
        } else if self.hi <= 0.0 {
            Interval::new(ph.lo.max(0.0), pl.hi)
        } else {
            Interval::new(0.0, pl.hi.max(ph.hi))
        }
    }

    /// Square root; poison if the interval contains negative numbers.
    ///
    /// Rigorous: IEEE 754 requires `sqrt` to be correctly rounded.
    pub fn sqrt(self) -> Interval {
        if self.is_nai() || self.lo.is_nan() || self.lo < 0.0 {
            return Interval::NAI;
        }
        Interval::new(dn(self.lo.sqrt()).max(0.0), up(self.hi.sqrt()))
    }

    /// Exponential function, with the endpoints widened by 4 ulps.
    ///
    /// **Weaker guarantee than the arithmetic operations.** This relies on the platform's `exp`
    /// being accurate to better than 4 ulps, which is true of the common math libraries but is
    /// not guaranteed by IEEE 754 or by Rust. It is provided for exploration; it is not used by
    /// the prover, the expression language or any certificate.
    pub fn exp_libm(self) -> Interval {
        if self.is_nai() {
            return Interval::NAI;
        }
        let (mut l, mut h) = (self.lo.exp(), self.hi.exp());
        for _ in 0..4 {
            l = dn(l);
            h = up(h);
        }
        Interval::new(l.max(0.0), h)
    }

    /// Natural logarithm, with the endpoints widened by 4 ulps; poison unless the whole interval
    /// is positive.
    ///
    /// **Weaker guarantee than the arithmetic operations**: the same assumption on the platform
    /// math library as [`Interval::exp_libm`].
    pub fn ln_libm(self) -> Interval {
        if self.is_nai() || self.lo.is_nan() || self.lo <= 0.0 {
            return Interval::NAI;
        }
        let (mut l, mut h) = (self.lo.ln(), self.hi.ln());
        for _ in 0..4 {
            l = dn(l);
            h = up(h);
        }
        Interval::new(l, h)
    }
}

impl From<f64> for Interval {
    /// The point interval of a double; see [`Interval::point`].
    fn from(x: f64) -> Interval {
        Interval::point(x)
    }
}

impl fmt::Display for Interval {
    /// Writes `[lo, hi]` with shortest round-trip endpoints, or `[nai]` for poison.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_nai() {
            write!(f, "[nai]")
        } else {
            write!(f, "[{}, {}]", self.lo, self.hi)
        }
    }
}

impl Add for Interval {
    type Output = Interval;
    #[inline]
    fn add(self, o: Interval) -> Interval {
        if self.is_nai() || o.is_nai() {
            return Interval::NAI;
        }
        Interval::new(add_dn(self.lo, o.lo), add_up(self.hi, o.hi))
    }
}
impl Sub for Interval {
    type Output = Interval;
    #[inline]
    fn sub(self, o: Interval) -> Interval {
        if self.is_nai() || o.is_nai() {
            return Interval::NAI;
        }
        Interval::new(add_dn(self.lo, -o.hi), add_up(self.hi, -o.lo))
    }
}
impl Neg for Interval {
    type Output = Interval;
    #[inline]
    fn neg(self) -> Interval {
        Interval::new(-self.hi, -self.lo)
    }
}
impl Mul for Interval {
    type Output = Interval;
    #[inline(always)]
    fn mul(self, o: Interval) -> Interval {
        if self.is_nai() || o.is_nai() {
            return Interval::NAI;
        }
        let (a0, a1, b0, b1) = (self.lo, self.hi, o.lo, o.hi);
        // Fast path: if the smallest and the largest of the four rounded products are both
        // non-zero numbers, no zero endpoint and no underflow to zero is involved in them, and
        // (rounding being monotone) they are the roundings of the extreme exact products.
        let p = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
        let (m, mm) = (min4(p), max4(p));
        if m != 0.0
            && mm != 0.0
            && !m.is_nan()
            && !mm.is_nan()
            && !p[1].is_nan()
            && !p[2].is_nan()
            && !p[3].is_nan()
        {
            return Interval::new(dn(m), up(mm));
        }
        // General case by signs (exact zeros stay exact; 0 * inf = 0): the extreme products are
        // known, except when both intervals contain 0 in their interior.
        if a0 >= 0.0 {
            if b0 >= 0.0 {
                Interval::new(mul_dn(a0, b0), mul_up(a1, b1))
            } else if b1 <= 0.0 {
                Interval::new(mul_dn(a1, b0), mul_up(a0, b1))
            } else {
                Interval::new(mul_dn(a1, b0), mul_up(a1, b1))
            }
        } else if a1 <= 0.0 {
            if b0 >= 0.0 {
                Interval::new(mul_dn(a0, b1), mul_up(a1, b0))
            } else if b1 <= 0.0 {
                Interval::new(mul_dn(a1, b1), mul_up(a0, b0))
            } else {
                Interval::new(mul_dn(a0, b1), mul_up(a0, b0))
            }
        } else if b0 >= 0.0 {
            Interval::new(mul_dn(a0, b1), mul_up(a1, b1))
        } else if b1 <= 0.0 {
            Interval::new(mul_dn(a1, b0), mul_up(a0, b0))
        } else {
            Interval::new(
                mul_dn(a0, b1).min(mul_dn(a1, b0)),
                mul_up(a0, b0).max(mul_up(a1, b1)),
            )
        }
    }
}
impl Div for Interval {
    type Output = Interval;
    fn div(self, o: Interval) -> Interval {
        if self.is_nai() || o.is_nai() {
            return Interval::NAI;
        }
        if o.lo <= 0.0 && o.hi >= 0.0 {
            return Interval::NAI;
        }
        let q = [
            self.lo / o.lo,
            self.lo / o.hi,
            self.hi / o.lo,
            self.hi / o.hi,
        ];
        if q.iter().any(|x| x.is_nan()) {
            return Interval::ENTIRE;
        } // inf / inf: unbounded numerator and denominator
        let lo = min4([
            div_dn(self.lo, o.lo),
            div_dn(self.lo, o.hi),
            div_dn(self.hi, o.lo),
            div_dn(self.hi, o.hi),
        ]);
        let hi = max4([
            div_up(self.lo, o.lo),
            div_up(self.lo, o.hi),
            div_up(self.hi, o.lo),
            div_up(self.hi, o.hi),
        ]);
        Interval::new(lo, hi)
    }
}

#[cfg(test)]
// negated comparisons are deliberate here: they assert that nothing is concluded from poison
#[allow(clippy::neg_cmp_op_on_partial_ord)]
mod tests {
    use super::*;
    use crate::testutil::Rng;
    #[test]
    fn outward_basic() {
        let a = Interval::point(0.1) + Interval::point(0.2);
        assert!(a.lo < 0.1 + 0.2 && 0.1 + 0.2 < a.hi);
        let t = Interval::point(1.0) / Interval::point(3.0);
        assert!(t.lo < 1.0 / 3.0 && 1.0 / 3.0 < t.hi);
        // 3 * (1/3) must contain 1
        assert!((t * Interval::point(3.0)).contains(1.0));
    }
    #[test]
    fn overflow_is_outward() {
        // pre-release bug: lower endpoint overflowing to +inf used to stay +inf (an empty interval
        // that "proved" anything)
        let big = Interval::point(f64::MAX);
        let s = big + big;
        assert!(s.lo == f64::MAX && s.hi == f64::INFINITY);
        let p = big * big;
        assert!(p.lo <= f64::MAX && p.hi == f64::INFINITY);
        let n = (-big) - big;
        assert!(n.lo == f64::NEG_INFINITY && n.hi == f64::MIN);
        assert!(!(p.hi < 0.0) && !p.is_nai());
    }
    #[test]
    fn zero_times_unbounded() {
        // pre-release bug: [0,0] * [-inf,inf] used to give [+inf,-inf] (all four products NaN were
        // dropped) and hi < 0 held
        let z = Interval::ZERO * Interval::ENTIRE;
        assert!(z.is_zero());
        // exact zeros are not widened (needed for non-strict conditions on a boundary such as eps =
        // 0)
        let b = Interval::new(0.0, 1.0) * Interval::new(-2.0, -1.0);
        assert!(b.hi == 0.0 && b.lo <= -2.0);
        assert!(
            (Interval::point(3.0) + Interval::ZERO) == Interval::point(3.0)
                && (Interval::ZERO / Interval::point(3.0)).is_zero()
                && (Interval::point(3.0) - Interval::point(3.0)).contains(0.0)
        );
        // underflow is still widened
        let u = Interval::point(1e-200) * Interval::point(1e-200);
        assert!(u.lo < 1e-320 && u.hi > 0.0);
        let w = Interval::new(0.0, 1.0) * Interval::new(1.0, f64::INFINITY);
        assert!(w.lo <= 0.0 && w.hi == f64::INFINITY);
    }
    #[test]
    fn division_by_zero_is_poison() {
        let d = Interval::point(1.0) / Interval::new(-1.0, 1.0);
        assert!(d.is_nai());
        // pre-release bug: 0 * (1/[-1,1]) used to be "proven negative"
        let r = Interval::ZERO * d;
        assert!(r.is_nai() && !(r.hi < 0.0) && !(r.lo > 0.0));
        assert!(
            (d + Interval::point(1.0)).is_nai()
                && (-d).is_nai()
                && d.powi(2).is_nai()
                && (Interval::point(1.0) / d).is_nai()
        );
        assert!((Interval::point(1.0) / Interval::new(0.0, 1.0)).is_nai());
    }
    #[test]
    fn powers() {
        // odd power of an interval containing 0: tight, [-1, 8] up to rounding (was [-4, 8] by
        // repeated multiplication)
        let c = Interval::new(-1.0, 2.0).powi(3);
        assert!(c.lo <= -1.0 && c.lo > -1.0001 && c.hi >= 8.0 && c.hi < 8.0001);
        let s = Interval::new(-3.0, 2.0).powi(2);
        assert!(s.lo == 0.0 && s.hi >= 9.0 && s.hi < 9.0001);
        let s = Interval::new(-3.0, -2.0).powi(4);
        assert!(s.lo <= 16.0 && s.lo > 15.999 && s.hi >= 81.0 && s.hi < 81.001);
        assert!(Interval::new(-3.0, 2.0).powi(0) == Interval::point(1.0));
        assert!(Interval::ZERO.powi(0) == Interval::point(1.0) && Interval::ZERO.powi(5).is_zero());
        let p = Interval::point(0.1).powi(7);
        assert!(p.lo < 1e-7 && 1e-7 < p.hi && p.lo >= 0.0);
    }
    #[test]
    fn powers_random_enclose() {
        let mut r = Rng::new(7);
        for _ in 0..2000 {
            let a = r.uniform(-3.0, 3.0);
            let b = r.uniform(-3.0, 3.0);
            let (lo, hi) = (a.min(b), a.max(b));
            let n = (r.uniform(0.0, 9.0)) as u32;
            let x = Interval::new(lo, hi);
            let p = x.powi(n);
            for k in 0..=10 {
                let t = lo + (hi - lo) * k as f64 / 10.0;
                let t = t.max(lo).min(hi);
                assert!(
                    p.contains(t.powi(n as i32))
                        || (p.lo - t.powi(n as i32)).abs() < 1e-9 * p.mag().max(1.0),
                    "{:?}^{} at {}",
                    x,
                    n,
                    t
                );
            }
            // and against repeated interval multiplication
            let mut q = Interval::point(1.0);
            for _ in 0..n {
                q = q * x;
            }
            assert!(
                p.lo >= q.lo - 1e-9 * q.mag().max(1.0) && p.hi <= q.hi + 1e-9 * q.mag().max(1.0)
            );
        }
    }
    #[test]
    fn random_ops_enclose() {
        let mut r = Rng::new(11);
        for _ in 0..5000 {
            let mut iv = || {
                let a = r.uniform(-10.0, 10.0);
                let b = r.uniform(-10.0, 10.0);
                (Interval::new(a.min(b), a.max(b)), a + (b - a) * 0.3)
            };
            let (x, xs) = iv();
            let (y, ys) = iv();
            assert!(
                (x + y).contains(xs + ys) && (x - y).contains(xs - ys) && (x * y).contains(xs * ys)
            );
            let d = x / y;
            if !y.contains(0.0) {
                assert!(d.contains(xs / ys));
            } else {
                assert!(d.is_nai());
            }
        }
    }
    #[test]
    fn special_endpoints_enclose() {
        // zeros, subnormals, huge values and infinite endpoints: every finite sample of x op y lies
        // in the result (rounding is monotone, so the rounded sample must lie between the endpoints
        // too)
        let pool = [
            0.0,
            5e-324,
            1e-200,
            0.5,
            1.0,
            3.0,
            1e200,
            f64::MAX,
            f64::INFINITY,
        ];
        let mut ends = vec![];
        for &v in &pool {
            ends.push(v);
            ends.push(-v);
        }
        let mut ivs = vec![];
        for &a in &ends {
            for &b in &ends {
                if a <= b && a != f64::INFINITY && b != f64::NEG_INFINITY {
                    ivs.push(Interval::new(a, b));
                }
            }
        }
        let samples = |i: &Interval| -> Vec<f64> {
            let mut v = vec![];
            for &t in &ends {
                if t.is_finite() && i.contains(t) {
                    v.push(t);
                }
            }
            v
        };
        let mut n = 0;
        for x in &ivs {
            for y in &ivs {
                let (p, s, d) = (*x * *y, *x + *y, *x / *y);
                assert!(!p.is_nai() && !s.is_nai());
                for &u in &samples(x) {
                    for &v in &samples(y) {
                        n += 1;
                        assert!(
                            p.contains(u * v),
                            "{:?} * {:?} = {:?} misses {} * {}",
                            x,
                            y,
                            p,
                            u,
                            v
                        );
                        assert!(
                            s.contains(u + v),
                            "{:?} + {:?} = {:?} misses {} + {}",
                            x,
                            y,
                            s,
                            u,
                            v
                        );
                        if !y.contains(0.0) {
                            assert!(
                                d.contains(u / v),
                                "{:?} / {:?} = {:?} misses {} / {}",
                                x,
                                y,
                                d,
                                u,
                                v
                            );
                        } else {
                            assert!(d.is_nai());
                        }
                    }
                }
                // the sign-free formulation gives the same or a wider interval
                let mut c = vec![];
                for a in [x.lo, x.hi] {
                    for b in [y.lo, y.hi] {
                        c.push(if a == 0.0 || b == 0.0 { 0.0 } else { a * b });
                    }
                }
                let (lo, hi) = (
                    c.iter().cloned().fold(f64::INFINITY, f64::min),
                    c.iter().cloned().fold(f64::NEG_INFINITY, f64::max),
                );
                assert!(
                    p.lo <= lo && hi <= p.hi && p.lo >= lo.next_down() && p.hi <= hi.next_up(),
                    "{:?} * {:?} = {:?} vs [{}, {}]",
                    x,
                    y,
                    p,
                    lo,
                    hi
                );
            }
        }
        assert!(n > 100000);
    }
    #[test]
    fn elementary() {
        assert!(
            Interval::new(-1.0, 0.5).ln_libm().is_nai()
                && Interval::new(0.0, 0.5).ln_libm().is_nai()
                && Interval::new(-1.0, 4.0).sqrt().is_nai()
        );
        let e = Interval::point(1.0).exp_libm();
        assert!(e.lo < std::f64::consts::E && std::f64::consts::E < e.hi);
        let l = Interval::new(1.0, std::f64::consts::E).ln_libm();
        assert!(l.lo < 0.0 && l.hi > 0.9999999);
        let s = Interval::new(0.0, 2.0).sqrt();
        assert!(s.lo == 0.0 && s.hi > std::f64::consts::SQRT_2);
        assert!(Interval::new(-1e300, 1e300).exp_libm().lo == 0.0);
    }
    #[test]
    fn exact_midpoints() {
        assert_eq!(Interval::new(-2.0, 2.0).mid_exact(), Some(0.0));
        assert_eq!(Interval::new(0.0, 1.0).mid_exact(), Some(0.5));
        // pre-release bug: after ~53 bisections towards 1 the midpoint is no longer representable
        // (the old prover rounded it)
        let b = Interval::new(1.0 - f64::EPSILON / 2.0, 1.0);
        assert_eq!(b.mid_exact(), None);
        assert_eq!(Interval::point(1.0).mid_exact(), None);
        assert_eq!(Interval::new(0.0, f64::MIN_POSITIVE).mid_exact(), None);
    }
}
