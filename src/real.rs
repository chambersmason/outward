//! The [`Real`] trait: the minimal scalar interface shared by `f64`, [`DD`](crate::DD) and
//! [`Ad`](crate::Ad).
//!
//! Numerical kernels that only need field operations and comparisons (for example
//! [`focal::focal_values`](crate::focal::focal_values) and [`linalg::solve`](crate::linalg::solve))
//! are written once against this trait and then run in double precision, in double-double
//! precision, or with derivatives attached.

use std::ops::{Add, Div, Mul, Neg, Sub};

/// A real scalar with field operations and an ordering.
///
/// Implemented for `f64`, [`DD`](crate::DD) and [`Ad<T, N>`](crate::Ad) (for which comparisons
/// look at the value only). The trait is deliberately small; it is not a general numeric tower.
pub trait Real:
    Copy
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Div<Output = Self>
    + Neg<Output = Self>
    + PartialOrd
    + Send
    + Sync
    + 'static
{
    /// Converts a double exactly.
    fn from_f64(x: f64) -> Self;
    /// Rounds to the nearest double (for [`Ad`](crate::Ad): the value, without derivatives).
    fn to_f64(self) -> f64;
    /// The additive identity.
    fn zero() -> Self {
        Self::from_f64(0.0)
    }
    /// The multiplicative identity.
    fn one() -> Self {
        Self::from_f64(1.0)
    }
    /// Absolute value.
    fn abs(self) -> Self;
}

impl Real for f64 {
    fn from_f64(x: f64) -> f64 {
        x
    }
    fn to_f64(self) -> f64 {
        self
    }
    fn abs(self) -> f64 {
        f64::abs(self)
    }
}
