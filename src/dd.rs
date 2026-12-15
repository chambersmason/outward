//! Double-double arithmetic: about 32 significant decimal digits from pairs of doubles.
//!
//! A [`DD`] is an unevaluated sum `hi + lo` of two doubles with `|lo| <= ulp(hi) / 2`. The
//! algorithms are the classical error-free transformations of Dekker and Knuth, with the
//! FMA-based product, as in the QD library of Hida, Li and Bailey.
//!
//! Double-double arithmetic is **not rigorous**: results carry a small relative error (a few
//! units in the 32nd digit) and nothing tracks it. In this crate it is used for searches and
//! for polishing approximate solutions, which are then proven by other means (interval
//! arithmetic, exact rational certificates). For enclosures use [`Interval`](crate::Interval).
//!
//! ```
//! use outward::DD;
//! let x: DD = "1e-20".parse().unwrap();
//! let d = (DD::ONE + x) - DD::ONE; // a double would return 0 here
//! assert!((d.to_f64() - 1e-20).abs() < 1e-35);
//! ```

use crate::real::Real;
use std::fmt;
use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::str::FromStr;

/// A double-double number `hi + lo` (about 106 bits of significand).
///
/// The fields are public so that values can be inspected and constructed exactly, but arithmetic
/// assumes the pair is normalised (`|lo| <= ulp(hi) / 2`), which every operation of this type
/// maintains.
#[derive(Clone, Copy, Debug, Default, PartialEq, PartialOrd)]
pub struct DD {
    /// The leading double: the value rounded to nearest.
    pub hi: f64,
    /// The trailing double: the rounding error of `hi`.
    pub lo: f64,
}

/// `a + b = s + e` exactly (Knuth).
#[inline]
fn two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    let bb = s - a;
    (s, (a - (s - bb)) + (b - bb))
}

/// `a + b = s + e` exactly, assuming `|a| >= |b|` (Dekker).
#[inline]
fn quick_two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    (s, b - (s - a))
}

/// `a * b = p + e` exactly (barring overflow and underflow), using a fused multiply-add.
#[inline]
fn two_prod(a: f64, b: f64) -> (f64, f64) {
    let p = a * b;
    (p, a.mul_add(b, -p))
}

impl DD {
    /// Zero.
    pub const ZERO: DD = DD { hi: 0.0, lo: 0.0 };
    /// One.
    pub const ONE: DD = DD { hi: 1.0, lo: 0.0 };

    /// Converts a double exactly.
    #[inline]
    pub const fn new(x: f64) -> DD {
        DD { hi: x, lo: 0.0 }
    }

    /// The exact sum of two doubles.
    #[inline]
    pub fn from_sum(a: f64, b: f64) -> DD {
        let (hi, lo) = two_sum(a, b);
        DD { hi, lo }
    }

    /// The exact product of two doubles (barring overflow and underflow).
    #[inline]
    pub fn from_product(a: f64, b: f64) -> DD {
        let (hi, lo) = two_prod(a, b);
        DD { hi, lo }
    }

    /// Rounds to the nearest double.
    #[inline]
    pub fn to_f64(self) -> f64 {
        self.hi + self.lo
    }

    /// Absolute value.
    #[inline]
    pub fn abs(self) -> DD {
        if self.hi < 0.0 {
            -self
        } else {
            self
        }
    }

    /// `self` raised to a non-negative integer power, by binary exponentiation.
    pub fn powi(self, n: u32) -> DD {
        let (mut r, mut b, mut k) = (DD::ONE, self, n);
        while k > 0 {
            if k & 1 == 1 {
                r *= b;
            }
            b = b * b;
            k >>= 1;
        }
        r
    }

    /// Formats the value in scientific notation with `digits` significant digits (truncated, not
    /// rounded), for example `-1.50000e0`. Zero is written `0`. More than 32 digits are not
    /// meaningful.
    pub fn to_string_digits(self, digits: usize) -> String {
        if self.hi == 0.0 {
            return "0".to_string();
        }
        if !self.hi.is_finite() {
            return format!("{}", self.hi);
        }
        let neg = self.hi < 0.0;
        let mut x = self.abs();
        let mut e = x.hi.log10().floor() as i32;
        let ten = DD::new(10.0);
        let p = ten.powi(e.unsigned_abs());
        x = if e >= 0 { x / p } else { x * p };
        if x.hi >= 10.0 {
            x /= ten;
            e += 1;
        }
        if x.hi < 1.0 {
            x *= ten;
            e -= 1;
        }
        let mut s = String::new();
        for i in 0..digits {
            let d = x.hi.floor().clamp(0.0, 9.0);
            s.push(char::from(b'0' + d as u8));
            if i == 0 {
                s.push('.');
            }
            x = (x - DD::new(d)) * ten;
        }
        format!("{}{}e{}", if neg { "-" } else { "" }, s, e)
    }
}

/// The error returned when a string is not a decimal number (see [`DD::from_str`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseDdError(String);

impl fmt::Display for ParseDdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid decimal number {:?}", self.0)
    }
}

impl std::error::Error for ParseDdError {}

impl FromStr for DD {
    type Err = ParseDdError;

    /// Parses a decimal number such as `-0.125`, `2.5e3` or
    /// `3.14159265358979323846264338327950288`.
    ///
    /// Accepted: an optional sign, digits with an optional decimal point (at least one digit), and
    /// an optional exponent `e` / `E` with an optional sign. Surrounding whitespace is ignored.
    /// The result is accurate to about 32 significant digits; it is not guaranteed to be the
    /// correctly rounded double-double.
    fn from_str(src: &str) -> Result<DD, ParseDdError> {
        let err = || ParseDdError(src.to_string());
        let s = src.trim();
        let (neg, s) = match s.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, s.strip_prefix('+').unwrap_or(s)),
        };
        let (mant, exp) = match s.find(['e', 'E']) {
            Some(i) => (&s[..i], s[i + 1..].parse::<i32>().map_err(|_| err())?),
            None => (s, 0),
        };
        let ten = DD::new(10.0);
        let (mut r, mut e, mut after, mut ndigits) = (DD::ZERO, exp, false, 0usize);
        for ch in mant.chars() {
            if ch == '.' && !after {
                after = true;
                continue;
            }
            let d = ch.to_digit(10).ok_or_else(err)?;
            r = r * ten + DD::new(d as f64);
            ndigits += 1;
            if after {
                e = e.checked_sub(1).ok_or_else(err)?;
            }
        }
        if ndigits == 0 {
            return Err(err());
        }
        let p = ten.powi(e.unsigned_abs());
        let r = if e >= 0 { r * p } else { r / p };
        Ok(if neg { -r } else { r })
    }
}

impl From<f64> for DD {
    fn from(x: f64) -> DD {
        DD::new(x)
    }
}

impl Add for DD {
    type Output = DD;
    #[inline]
    fn add(self, b: DD) -> DD {
        let (s1, s2) = two_sum(self.hi, b.hi);
        let (t1, t2) = two_sum(self.lo, b.lo);
        let s2 = s2 + t1;
        let (s1, s2) = quick_two_sum(s1, s2);
        let s2 = s2 + t2;
        let (hi, lo) = quick_two_sum(s1, s2);
        DD { hi, lo }
    }
}

impl Neg for DD {
    type Output = DD;
    #[inline]
    fn neg(self) -> DD {
        DD {
            hi: -self.hi,
            lo: -self.lo,
        }
    }
}

impl Sub for DD {
    type Output = DD;
    #[inline]
    fn sub(self, b: DD) -> DD {
        self + (-b)
    }
}

impl Mul for DD {
    type Output = DD;
    #[inline]
    fn mul(self, b: DD) -> DD {
        let (p1, p2) = two_prod(self.hi, b.hi);
        let p2 = p2 + (self.hi * b.lo + self.lo * b.hi);
        let (hi, lo) = quick_two_sum(p1, p2);
        DD { hi, lo }
    }
}

impl Div for DD {
    type Output = DD;
    #[inline]
    fn div(self, b: DD) -> DD {
        // long division: three quotient digits, each corrected by the exact remainder
        let q1 = self.hi / b.hi;
        let r = self - b * DD::new(q1);
        let q2 = r.hi / b.hi;
        let r = r - b * DD::new(q2);
        let q3 = r.hi / b.hi;
        let (q1, q2) = quick_two_sum(q1, q2);
        DD { hi: q1, lo: q2 } + DD::new(q3)
    }
}

impl AddAssign for DD {
    #[inline]
    fn add_assign(&mut self, b: DD) {
        *self = *self + b;
    }
}

impl SubAssign for DD {
    #[inline]
    fn sub_assign(&mut self, b: DD) {
        *self = *self - b;
    }
}

impl MulAssign for DD {
    #[inline]
    fn mul_assign(&mut self, b: DD) {
        *self = *self * b;
    }
}

impl DivAssign for DD {
    #[inline]
    fn div_assign(&mut self, b: DD) {
        *self = *self / b;
    }
}

impl fmt::Display for DD {
    /// Scientific notation with 32 significant digits; see [`DD::to_string_digits`].
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_string_digits(32))
    }
}

impl Real for DD {
    fn from_f64(x: f64) -> DD {
        DD::new(x)
    }
    fn to_f64(self) -> f64 {
        DD::to_f64(self)
    }
    fn abs(self) -> DD {
        DD::abs(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dd(s: &str) -> DD {
        s.parse().unwrap()
    }

    #[test]
    fn arithmetic_to_30_digits() {
        let a = dd("3.14159265358979323846264338327950288");
        let b = dd("2.71828182845904523536028747135266250");
        assert!((a * b)
            .to_string_digits(30)
            .starts_with("8.5397342226735670654635508695"));
        assert!((a + b)
            .to_string_digits(30)
            .starts_with("5.8598744820488384738229308546"));
        assert!((a / b)
            .to_string_digits(30)
            .starts_with("1.1557273497909217179100931833"));
        let back = (a / b) * b - a;
        assert!(back.to_f64().abs() < 1e-30);
    }

    #[test]
    fn keeps_what_a_double_loses() {
        let x = dd("1e-20");
        let d = (DD::ONE + x) - DD::ONE;
        assert!((d.to_f64() - 1e-20).abs() < 1e-35);
        assert_eq!((1.0f64 + 1e-20) - 1.0, 0.0);
        let third = DD::ONE / DD::new(3.0);
        assert!((third * DD::new(3.0) - DD::ONE).to_f64().abs() < 1e-31);
    }

    #[test]
    fn strings() {
        assert_eq!(dd("-0.125").to_f64(), -0.125);
        assert_eq!(dd("2.5e3").to_f64(), 2500.0);
        assert_eq!(dd(" +7 ").to_f64(), 7.0);
        assert_eq!(DD::ZERO.to_string_digits(5), "0");
        assert!(dd("-1.5").to_string_digits(6).starts_with("-1.50000e0"));
        let t = dd("0.1");
        assert!((t * DD::new(10.0) - DD::ONE).to_f64().abs() < 1e-31);
        assert!(DD::new(-2.0).abs() == DD::new(2.0) && DD::new(1.0) < DD::new(2.0));
        for bad in [
            "", "-", ".", "1e", "x", "1.2.3", "1e2e3", "0x10", "--1", "1 2",
        ] {
            assert!(bad.parse::<DD>().is_err(), "{:?} should not parse", bad);
        }
    }

    #[test]
    fn exact_sums_and_products() {
        let s = DD::from_sum(1.0, 1e-30);
        assert!(s.hi == 1.0 && s.lo == 1e-30);
        let p = DD::from_product(1.0 + f64::EPSILON, 1.0 + f64::EPSILON);
        assert!(p.hi == 1.0 + 2.0 * f64::EPSILON && p.lo == f64::EPSILON * f64::EPSILON);
        assert_eq!(DD::new(3.0).powi(4).to_f64(), 81.0);
        assert_eq!(DD::new(3.0).powi(0), DD::ONE);
    }
}
