//! # outward
//!
//! Rigorous numerics with proofs you can replay: outward-rounded interval arithmetic, an
//! interval branch-and-bound prover whose certificates are re-checked in exact rational
//! arithmetic by a standalone Python script, and the floating-point tools (double-double
//! numbers, forward-mode derivatives, focal values) used to find what is then proven.
//!
//! The library has no dependencies beyond `std` and contains no `unsafe` code.
//!
//! | Module | Contents | Rigorous? |
//! |---|---|---|
//! | [`interval`] | [`Interval`]: outward-rounded `f64` intervals | yes |
//! | [`expr`] | expression language, exact literals, symbolic derivatives | yes |
//! | [`bnb`] | branch-and-bound prover, proof replay | yes |
//! | [`certificate`] | statements and certificates as text / JSON | yes |
//! | [`dd`] | [`DD`]: double-double numbers, about 32 digits | no (floating point) |
//! | [`ad`] | [`Ad`]: forward-mode automatic differentiation | no (as its scalar) |
//! | [`focal`] | focal values (Lyapunov quantities) of planar vector fields | no (floating point) |
//! | [`linalg`] | a small dense linear solver over [`Real`] | no (floating point) |
//!
//! # Proving an inequality
//!
//! The Motzkin polynomial `x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1` is non-negative but is not a sum of
//! squares. Adding `1/100` makes it positive, which a branch-and-bound proof can establish:
//!
//! ```
//! use outward::certificate::Statement;
//! use outward::bnb::{Options, Outcome};
//!
//! let statement = Statement::new(
//!     &["x", "y"],
//!     &[("-2", "2"), ("-2", "2")],
//!     &[&["x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100 > 0"]],
//! )?; match statement.prove(&Options::default())? {
//!     Outcome::Proven(proof) => {
//!         let certificate = statement.certificate(&proof);
//!         assert_eq!(certificate.verify(), Ok(proof.leaves));
//!         let json = certificate.to_json(); // check it with: python3 python/replay.py cert.json
//!         assert!(json.starts_with('{'));
//!     }
//!     Outcome::Counterexample(point) => panic!("false at {point:?}"),
//!     Outcome::GaveUp { .. } => panic!("undecided"),
//! }
//! # Ok::<(), String>(())
//! ```
//!
//! What exactly a replayed certificate proves, and what has to be trusted, is spelled out in
//! `docs/SOUNDNESS.md` in the repository.

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod ad;
pub mod bnb;
pub mod certificate;
pub mod dd;
pub mod expr;
pub mod focal;
pub mod interval;
pub mod linalg;
pub mod real;

#[cfg(test)]
mod testutil;

pub use ad::Ad;
pub use dd::DD;
pub use expr::Expr;
pub use interval::Interval;
pub use real::Real;
