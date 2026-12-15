//! # outward
//!
//! Rigorous numerics with proofs you can replay. See the README for an overview.

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod ad;
pub mod dd;
pub mod linalg;
pub mod real;

pub use ad::Ad;
pub use dd::DD;
pub use real::Real;
