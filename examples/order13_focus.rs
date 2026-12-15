//! A cubic system with a weak focus of order 13: the floating-point half of the reproduction.
//!
//! The system is
//!
//! ```text
//! u' = -v + P20 u^2 + P11 u v + P02 v^2 + P30 u^3 + P21 u^2 v + P12 u v^2 + P03 v^3
//! v' =  u + Q20 u^2 + Q11 u v + Q02 v^2 + Q30 u^3 + Q21 u^2 v + Q12 u v^2 + Q03 v^3
//! ```
//!
//! with `P21` and `P03` fixed and twelve unknown coefficients. A weak focus of order 13 is a
//! point where the focal values `eta_1 .. eta_12` vanish and `eta_13` does not.
//!
//! This example starts from the coefficients rounded to 12 digits and runs Newton's method in
//! double-double arithmetic, with the 12 x 12 Jacobian from forward-mode differentiation
//! (`Ad<DD, 12>`). It converges to within about 1e-24 of the centre of the certified box and
//! prints `eta_13`. The problem is ill-conditioned, which costs the remaining digits of
//! double-double precision; the 60-digit centre used by the certificate was refined with
//! multiprecision arithmetic outside this crate.
//!
//! **This is not the proof.** Floating-point Newton iterations find the point; the proof that an
//! exact zero exists nearby, with a nonsingular Jacobian and `eta_13 != 0`, is the Krawczyk test
//! in exact rational interval arithmetic:
//!
//! ```text
//! cargo run --release -p outward-cli -- assemble \
//!     python/focus_template.py examples/order13/problem.py target/order13
//! ```
//!
//! Run this example with `cargo run --release --example order13_focus`.

use outward::focal::{focal_values, Forms};
use outward::linalg::solve;
use outward::{Ad, DD};

const N: usize = 12;
type A = Ad<DD, N>;

/// The two fixed coefficients.
const P21: &str = "-0.08169951";
const P03: &str = "-0.39133412";

/// The unknowns, in the order used below, with the centre of the certified box (40 digits).
const CERTIFIED: [(&str, &str); N] = [
    ("P20", "-0.2397177533700458000598985459602668560635"),
    ("P11", "0.709005967338520426657268010580476773553"),
    ("P02", "0.7670381213695987859508710614464211162101"),
    ("Q20", "-0.2614606743208778663966355322140899994394"),
    ("Q11", "0.1626296621520576207759972358700855734879"),
    ("Q02", "-0.1751497253837084761970558588793934004115"),
    ("P30", "-0.3750073910956683317125805735766250761464"),
    ("P12", "0.8735884880681725892349578307872105571781"),
    ("Q30", "-0.1610696050977920071305804269254301205201"),
    ("Q21", "0.9999999910083238089015768663627885726001"),
    ("Q12", "0.515609001482225043274109582976646065545"),
    ("Q03", "-0.2664662772257576202139897409265204606007"),
];

fn dd(s: &str) -> DD {
    s.parse().expect("a decimal number")
}

/// The homogeneous parts of the field for the unknowns `x`.
fn field(x: &[A; N]) -> (Forms<A>, Forms<A>) {
    let c = |s: &str| A::cst(dd(s));
    let (zero, one) = (A::cst(DD::ZERO), A::cst(DD::ONE));
    let [p20, p11, p02, q20, q11, q02, p30, p12, q30, q21, q12, q03] = *x;
    let f = vec![
        vec![zero],
        vec![zero, -one],
        vec![p20, p11, p02],
        vec![p30, c(P21), p12, c(P03)],
    ];
    let g = vec![
        vec![zero],
        vec![one, zero],
        vec![q20, q11, q02],
        vec![q30, q21, q12, q03],
    ];
    (f, g)
}

fn main() {
    // start from the certified centre rounded to 12 significant digits
    let mut x: Vec<DD> = CERTIFIED
        .iter()
        .map(|(_, s)| {
            DD::new(
                format!("{:.12e}", s.parse::<f64>().unwrap())
                    .parse()
                    .unwrap(),
            )
        })
        .collect();

    println!("Newton's method for eta_1 = ... = eta_12 = 0 in double-double arithmetic");
    println!("{:>4}  {:>12}  {:>12}", "step", "max |eta_k|", "max |dx|");
    let mut eta13 = DD::ZERO;
    for step in 0..12 {
        let vars: [A; N] = std::array::from_fn(|i| A::var(x[i], i));
        let (f, g) = field(&vars);
        let eta = focal_values(&f, &g, N + 1).expect("the linear part is a centre");
        eta13 = eta[N].v;
        let residual = eta[..N]
            .iter()
            .fold(0.0f64, |m, e| m.max(e.v.to_f64().abs()));
        let jacobian: Vec<Vec<DD>> = eta[..N].iter().map(|e| e.g.to_vec()).collect();
        let rhs: Vec<DD> = eta[..N].iter().map(|e| -e.v).collect();
        let dx = solve(jacobian, rhs).expect("the Jacobian is nonsingular");
        let size = dx.iter().fold(0.0f64, |m, d| m.max(d.to_f64().abs()));
        println!("{:>4}  {:>12.3e}  {:>12.3e}", step, residual, size);
        for (xi, di) in x.iter_mut().zip(&dx) {
            *xi += *di;
        }
        // the iteration stalls at the accuracy double-double arithmetic allows here
        if size < 1e-22 {
            break;
        }
    }

    println!();
    println!("coefficients and their distance from the centre of the certified box:");
    let mut worst = 0.0f64;
    for ((name, certified), xi) in CERTIFIED.iter().zip(&x) {
        let dist = (*xi - dd(certified)).to_f64().abs();
        worst = worst.max(dist);
        println!("  {} = {:<32} {:.1e}", name, xi.to_string_digits(24), dist);
    }
    println!("  P21 = {} (fixed), P03 = {} (fixed)", P21, P03);
    println!();
    println!("eta_13 = {}", eta13.to_string_digits(20));
    println!("largest distance from the certified centre: {:.1e}", worst);
    println!();
    println!("These are floating-point values. The proof is the exact Krawczyk certificate:");
    println!("  cargo run --release -p outward-cli -- assemble \\");
    println!("      python/focus_template.py examples/order13/problem.py target/order13");

    // the certified enclosure of eta_13 on the box is [-0.0006828917004, -0.0006801046855]
    assert!(-0.00068290 < eta13.to_f64() && eta13.to_f64() < -0.00068010);
    assert!(worst < 1e-22, "Newton did not reach the certified solution");
}
