//! Forward-mode automatic differentiation: a value together with `N` partial derivatives.
//!
//! [`Ad<T, N>`] works over any [`Real`] scalar, so the same code gives gradients in `f64` or in
//! double-double precision (`Ad<DD, N>`). Because `Ad` itself implements [`Real`], any kernel
//! written against that trait can be differentiated without change.
//!
//! ```
//! use outward::Ad;
//! // f(x, y) = x^2 * y at (3, 2): value 18, gradient (12, 9)
//! let x = Ad::<f64, 2>::var(3.0, 0);
//! let y = Ad::<f64, 2>::var(2.0, 1);
//! let f = x * x * y;
//! assert_eq!((f.v, f.g), (18.0, [12.0, 9.0]));
//! ```

use crate::real::Real;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// A value `v` and its gradient `g` with respect to `N` independent variables.
///
/// Equality and ordering compare the values only and ignore the derivatives.
#[derive(Clone, Copy, Debug)]
pub struct Ad<T: Real, const N: usize> {
    /// The value.
    pub v: T,
    /// The partial derivatives with respect to the `N` variables.
    pub g: [T; N],
}

impl<T: Real, const N: usize> Ad<T, N> {
    /// A constant: all derivatives are zero.
    pub fn cst(v: T) -> Self {
        Ad {
            v,
            g: [T::zero(); N],
        }
    }

    /// The `i`-th independent variable with value `v`: derivative one in slot `i`.
    ///
    /// # Panics
    ///
    /// Panics if `i >= N`.
    pub fn var(v: T, i: usize) -> Self {
        let mut g = [T::zero(); N];
        g[i] = T::one();
        Ad { v, g }
    }
}

impl<T: Real, const N: usize> Add for Ad<T, N> {
    type Output = Self;
    #[inline]
    fn add(self, o: Self) -> Self {
        let mut g = self.g;
        for (a, b) in g.iter_mut().zip(o.g) {
            *a = *a + b;
        }
        Ad { v: self.v + o.v, g }
    }
}

impl<T: Real, const N: usize> Sub for Ad<T, N> {
    type Output = Self;
    #[inline]
    fn sub(self, o: Self) -> Self {
        let mut g = self.g;
        for (a, b) in g.iter_mut().zip(o.g) {
            *a = *a - b;
        }
        Ad { v: self.v - o.v, g }
    }
}

impl<T: Real, const N: usize> Neg for Ad<T, N> {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        let mut g = self.g;
        for a in g.iter_mut() {
            *a = -*a;
        }
        Ad { v: -self.v, g }
    }
}

impl<T: Real, const N: usize> Mul for Ad<T, N> {
    type Output = Self;
    #[inline]
    fn mul(self, o: Self) -> Self {
        let mut g = self.g;
        for (a, b) in g.iter_mut().zip(o.g) {
            *a = self.v * b + o.v * *a;
        }
        Ad { v: self.v * o.v, g }
    }
}

impl<T: Real, const N: usize> Div for Ad<T, N> {
    type Output = Self;
    #[inline]
    fn div(self, o: Self) -> Self {
        let q = self.v / o.v;
        let mut g = self.g;
        for (a, b) in g.iter_mut().zip(o.g) {
            *a = (*a - q * b) / o.v;
        }
        Ad { v: q, g }
    }
}

impl<T: Real, const N: usize> PartialEq for Ad<T, N> {
    fn eq(&self, o: &Self) -> bool {
        self.v == o.v
    }
}

impl<T: Real, const N: usize> PartialOrd for Ad<T, N> {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        self.v.partial_cmp(&o.v)
    }
}

impl<T: Real, const N: usize> Real for Ad<T, N> {
    fn from_f64(x: f64) -> Self {
        Ad::cst(T::from_f64(x))
    }
    fn to_f64(self) -> f64 {
        self.v.to_f64()
    }
    fn abs(self) -> Self {
        if self.v < T::zero() {
            -self
        } else {
            self
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dd::DD;

    #[test]
    fn product_quotient_rules() {
        type A = Ad<f64, 2>;
        let (x, y) = (A::var(1.5, 0), A::var(-0.75, 1));
        // f = x^2 y - x/y + 2y
        let f = x * x * y - x / y + A::cst(2.0) * y;
        assert!((f.v - (1.5 * 1.5 * -0.75 - 1.5 / -0.75 + 2.0 * -0.75)).abs() < 1e-15);
        // df/dx = 2xy - 1/y, df/dy = x^2 + x/y^2 + 2
        assert!((f.g[0] - (2.0 * 1.5 * -0.75 - 1.0 / -0.75)).abs() < 1e-14);
        assert!((f.g[1] - (1.5 * 1.5 + 1.5 / (0.75 * 0.75) + 2.0)).abs() < 1e-14);
        let n = -f;
        assert!(n.v == -f.v && n.g[0] == -f.g[0]);
        assert!(A::cst(3.0).g == [0.0, 0.0] && (x - x).g == [0.0, 0.0]);
        assert!(A::cst(-2.0).abs().v == 2.0 && A::cst(-2.0) < A::cst(1.0));
    }

    #[test]
    fn works_over_double_double() {
        type A = Ad<DD, 1>;
        // d/dx x^3 = 3 x^2 = 0.27 at x = 0.3
        let x = A::var("0.3".parse().unwrap(), 0);
        let f = x * x * x;
        let want: DD = "0.27".parse().unwrap();
        assert!((f.g[0] - want).to_f64().abs() < 1e-30);
    }
}
