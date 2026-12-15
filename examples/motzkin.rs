//! The Motzkin benchmark: natural interval extension versus the mean value test.
//!
//! The Motzkin polynomial `M(x, y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1` is non-negative on the
//! plane but is not a sum of squares of polynomials, and it vanishes at `(±1, ±1)`. Here we prove
//! `M(x, y) + 1/100 > 0` on the box `[-2, 2]^2` twice: once with plain interval evaluation on
//! every leaf, once with the mean value test. Both proofs are written as certificates that
//! `python/replay.py` re-checks in exact rational arithmetic.
//!
//! ```text
//! cargo run --release --example motzkin
//! python3 python/replay.py target/motzkin_mean_value.json
//! ```

use outward::bnb::{Options, Outcome};
use outward::certificate::Statement;
use std::time::Instant;

fn main() -> Result<(), String> {
    let statement = Statement::new(
        &["x", "y"],
        &[("-2", "2"), ("-2", "2")],
        &[&["x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100 > 0"]],
    )?;
    std::fs::create_dir_all("target").map_err(|e| e.to_string())?;

    println!("M(x, y) + 1/100 > 0 on [-2, 2]^2");
    println!(
        "{:<22} {:>8} {:>10} {:>12}  certificate",
        "leaf test", "leaves", "search", "size"
    );
    let runs = [
        (
            "natural extension",
            Options::natural(),
            "target/motzkin_natural.json",
        ),
        (
            "mean value form",
            Options::default(),
            "target/motzkin_mean_value.json",
        ),
    ];
    for (name, options, path) in runs {
        let t = Instant::now();
        let outcome = statement.prove(&options)?;
        let secs = t.elapsed().as_secs_f64();
        let Outcome::Proven(proof) = outcome else {
            return Err(format!("{name}: not proven"));
        };
        let certificate = statement.certificate(&proof);
        // the quick check, in outward-rounded doubles; the exact one is python/replay.py
        assert_eq!(certificate.verify()?, proof.leaves);
        let json = certificate.to_json();
        std::fs::write(path, &json).map_err(|e| e.to_string())?;
        println!(
            "{:<22} {:>8} {:>8.3} s {:>10} B  {}",
            name,
            proof.leaves,
            secs,
            json.len(),
            path
        );
    }
    println!();
    println!("Replay in exact rational arithmetic:");
    println!("  python3 python/replay.py target/motzkin_mean_value.json");
    Ok(())
}
