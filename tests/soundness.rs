//! Property tests of the inclusion property, with exact or high-precision references.
//!
//! * Sums, differences, products and quotients are compared with the *exact* results, using
//!   error-free transformations: for doubles `a`, `b`, `DD::from_sum(a, b)` and
//!   `DD::from_product(a, b)` are exact, and an exact value `hi + lo` (with `hi` its rounding
//!   to nearest) compares with a double `d` like `hi` does, or like `lo` with 0 when `hi == d`.
//! * Powers, expression ranges and accepted leaves are compared with double-double evaluations
//!   at sample points (about 30 correct digits against the 16 of a double).
//!
//! All tests are deterministic (fixed seeds).

use outward::bnb::{check_clause, Clause};
use outward::expr::{self, Expr};
use outward::{Interval, DD};
use std::cmp::Ordering;

/// xorshift64
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    /// A double with a random sign, a random 53-bit significand and a binary exponent in
    /// `-span..=span`; occasionally zero or a small integer.
    fn double(&mut self, span: i32) -> f64 {
        match self.below(16) {
            0 => 0.0,
            1 => self.below(7) as f64 - 3.0,
            _ => {
                let m = 1.0 + self.unit();
                let e = self.below(2 * span as usize + 1) as i32 - span;
                let s = if self.below(2) == 0 { 1.0 } else { -1.0 };
                s * m * 2f64.powi(e)
            }
        }
    }
    /// A random interval (sometimes a point) and sample points of it, endpoints included.
    fn interval(&mut self, span: i32) -> (Interval, Vec<f64>) {
        let (a, b) = (self.double(span), self.double(span));
        let (lo, hi) = if self.below(8) == 0 {
            (a, a)
        } else {
            (a.min(b), a.max(b))
        };
        let mut pts = vec![lo, hi];
        for _ in 0..3 {
            let t = lo + (hi - lo) * self.unit();
            pts.push(t.clamp(lo, hi));
        }
        if lo <= 0.0 && 0.0 <= hi {
            pts.push(0.0);
        }
        (Interval::new(lo, hi), pts)
    }
}

/// Compares the exact real number `x.hi + x.lo` with the double `d`. Valid when `x.hi` is the
/// rounding to nearest of the exact value, as for `DD::from_sum` and `DD::from_product`.
fn cmp_exact(x: DD, d: f64) -> Ordering {
    match x.hi.partial_cmp(&d).expect("no NaN") {
        Ordering::Equal => x.lo.partial_cmp(&0.0).expect("no NaN"),
        other => other,
    }
}

fn contains_exact(iv: Interval, x: DD) -> bool {
    cmp_exact(x, iv.lo) != Ordering::Less && cmp_exact(x, iv.hi) != Ordering::Greater
}

#[test]
fn sums_differences_and_products_enclose_the_exact_results() {
    let mut r = Rng::new(1);
    let (mut checked, mut inexact) = (0u32, 0u32);
    for _ in 0..20_000 {
        let (x, xs) = r.interval(40);
        let (y, ys) = r.interval(40);
        let (s, d, p) = (x + y, x - y, x * y);
        for &u in &xs {
            for &v in &ys {
                let (es, ed, ep) = (
                    DD::from_sum(u, v),
                    DD::from_sum(u, -v),
                    DD::from_product(u, v),
                );
                assert!(contains_exact(s, es), "{x} + {y} = {s} misses {u} + {v}");
                assert!(contains_exact(d, ed), "{x} - {y} = {d} misses {u} - {v}");
                assert!(contains_exact(p, ep), "{x} * {y} = {p} misses {u} * {v}");
                checked += 3;
                inexact += (es.lo != 0.0) as u32 + (ed.lo != 0.0) as u32 + (ep.lo != 0.0) as u32;
            }
        }
        // the result is never wider than one ulp beyond the rounded extreme values
        if x.lo != x.hi || y.lo != y.hi {
            continue;
        }
        let (u, v) = (x.lo, y.lo);
        assert!(s.lo >= (u + v).next_down() && s.hi <= (u + v).next_up());
        assert!(p.lo >= (u * v).next_down() && p.hi <= (u * v).next_up());
    }
    // the test is not vacuous: most exact results are not doubles, so rounding to nearest alone
    // (without the outward step) would have failed it
    assert!(
        checked > 1_000_000 && inexact > checked / 3,
        "{inexact} of {checked}"
    );
}

#[test]
fn quotients_enclose_the_exact_results() {
    let mut r = Rng::new(2);
    let (mut checked, mut poisoned) = (0u32, 0u32);
    for _ in 0..20_000 {
        let (x, xs) = r.interval(40);
        let (y, ys) = r.interval(40);
        let q = x / y;
        if y.contains(0.0) {
            assert!(q.is_nai(), "{x} / {y} = {q} should be poison");
            poisoned += 1;
            continue;
        }
        for &u in &xs {
            for &v in &ys {
                // q.lo <= u / v <= q.hi  <=>  q.lo * v <= u <= q.hi * v  (reversed for v < 0);
                // the products are exact as double-doubles
                let (lo_v, hi_v) = (DD::from_product(q.lo, v), DD::from_product(q.hi, v));
                let (below, above) = if v > 0.0 { (lo_v, hi_v) } else { (hi_v, lo_v) };
                assert!(
                    cmp_exact(below, u) != Ordering::Greater
                        && cmp_exact(above, u) != Ordering::Less,
                    "{x} / {y} = {q} misses {u} / {v}"
                );
                checked += 1;
            }
        }
    }
    assert!(checked > 200_000 && poisoned > 500, "{checked} {poisoned}");
}

/// `lo - tol <= x <= hi + tol` for a double-double `x`.
fn contains_dd(iv: Interval, x: DD, tol: f64) -> bool {
    (x - DD::new(iv.lo)).to_f64() >= -tol && (DD::new(iv.hi) - x).to_f64() >= -tol
}

#[test]
fn powers_enclose_double_double_powers() {
    let mut r = Rng::new(3);
    for _ in 0..20_000 {
        let (x, xs) = r.interval(6);
        let n = r.below(13) as u32;
        let p = x.powi(n);
        assert!(!p.is_nai());
        if n % 2 == 0 && n > 0 {
            assert!(p.lo >= 0.0, "{x}^{n} = {p}");
        }
        for &u in &xs {
            let exact = DD::new(u).powi(n);
            let tol = 1e-28 * exact.to_f64().abs();
            assert!(
                contains_dd(p, exact, tol),
                "{x}^{n} = {p} misses {u}^{n} = {exact}"
            );
        }
    }
}

/// Double-double evaluation of an expression; literals are parsed from their decimal text.
fn eval_dd(e: &Expr, x: &[DD]) -> DD {
    match e {
        Expr::Num(_, text) => text.parse().expect("a decimal literal"),
        Expr::Int(k) => DD::new(*k as f64),
        Expr::Var(i) => x[*i],
        Expr::Add(a, b) => eval_dd(a, x) + eval_dd(b, x),
        Expr::Sub(a, b) => eval_dd(a, x) - eval_dd(b, x),
        Expr::Mul(a, b) => eval_dd(a, x) * eval_dd(b, x),
        Expr::Div(a, b) => eval_dd(a, x) / eval_dd(b, x),
        Expr::Neg(a) => -eval_dd(a, x),
        Expr::Pow(a, n) => eval_dd(a, x).powi(*n),
    }
}

/// A random polynomial or rational expression in x, y, z with values of moderate size.
fn random_expression(r: &mut Rng) -> String {
    let atoms = [
        "x",
        "y",
        "z",
        "2",
        "0.3",
        "1/3",
        "x^2",
        "y^3",
        "(x-y)",
        "(z+1/2)^2",
        "x*y",
        "(1+z^2)",
        "(x-0.1)^4",
        "z^5",
        "1e-3",
        "(y/7)",
    ];
    let mut s = String::new();
    for t in 0..(2 + r.below(4)) {
        if t > 0 {
            s.push_str(["+", "-", "*", "-"][r.below(4)]);
        }
        s.push_str(atoms[r.below(atoms.len())]);
        if r.below(5) == 0 {
            s.push_str("/(1+y^2)");
        }
    }
    s
}

/// A random box with dyadic endpoints in [-2, 3] and sample points of it (corners included).
fn random_box(r: &mut Rng) -> (Vec<Interval>, Vec<Vec<f64>>) {
    let b: Vec<Interval> = (0..3)
        .map(|_| {
            let lo = (r.below(17) as f64 - 8.0) / 4.0;
            Interval::new(lo, lo + [0.0, 0.125, 0.5, 1.0][r.below(4)])
        })
        .collect();
    let pts = (0..30)
        .map(|_| {
            b.iter()
                .map(|i| match r.below(4) {
                    0 => i.lo,
                    1 => i.hi,
                    _ => (i.lo + (i.hi - i.lo) * r.unit()).clamp(i.lo, i.hi),
                })
                .collect()
        })
        .collect();
    (b, pts)
}

#[test]
fn expression_ranges_enclose_double_double_samples() {
    let names: Vec<String> = ["x", "y", "z"].iter().map(|s| s.to_string()).collect();
    let mut r = Rng::new(4);
    let mut checked = 0;
    for _ in 0..1500 {
        let src = random_expression(&mut r);
        let e = expr::parse(&src, &names).unwrap();
        let grad: Vec<Expr> = (0..3).map(|i| expr::diff(&e, i)).collect();
        for _ in 0..4 {
            let (b, pts) = random_box(&mut r);
            let range = expr::eval(&e, &b);
            let grange: Vec<Interval> = grad.iter().map(|g| expr::eval(g, &b)).collect();
            assert!(!range.is_nai(), "{src} on {b:?}");
            for p in &pts {
                let pd: Vec<DD> = p.iter().map(|v| DD::new(*v)).collect();
                let v = eval_dd(&e, &pd);
                assert!(
                    contains_dd(range, v, 1e-24),
                    "{src} on {b:?} = {range} misses {v} at {p:?}"
                );
                // the symbolic derivative, enclosed on the box, contains the derivative at the
                // point
                for i in 0..3 {
                    let dv = eval_dd(&grad[i], &pd);
                    assert!(
                        contains_dd(grange[i], dv, 1e-24),
                        "d/dx{i} of {src} on {b:?}"
                    );
                }
                checked += 1;
            }
        }
    }
    assert!(checked > 100_000);
}

#[test]
fn accepted_leaves_are_negative_at_double_double_samples() {
    let names: Vec<String> = ["x", "y", "z"].iter().map(|s| s.to_string()).collect();
    let mut r = Rng::new(5);
    let mut accepted = [0usize; 2];
    for _ in 0..1500 {
        let src = format!("{} - {} < 0", random_expression(&mut r), r.below(4));
        let clause = Clause::new(expr::parse_cond(&src, &names).unwrap(), 3);
        for _ in 0..6 {
            let (b, pts) = random_box(&mut r);
            for test in 0..2u32 {
                if !check_clause(&clause, &b, test) {
                    continue;
                }
                accepted[test as usize] += 1;
                for p in &pts {
                    let pd: Vec<DD> = p.iter().map(|v| DD::new(*v)).collect();
                    let v = eval_dd(&clause.e, &pd);
                    assert!(
                        v.to_f64() < 1e-24,
                        "{src}: test {test} accepted {b:?} but the value is {v} at {p:?}"
                    );
                }
            }
        }
    }
    assert!(
        accepted[0] > 500 && accepted[1] > 500,
        "too few accepted boxes: {accepted:?}"
    );
}

#[test]
fn literals_enclose_their_decimal_values() {
    let mut r = Rng::new(6);
    let (mut points, mut wide) = (0, 0);
    for _ in 0..5000 {
        let digits = 1 + r.below(20);
        let mut s: String = (0..digits)
            .map(|_| char::from(b'0' + r.below(10) as u8))
            .collect();
        if r.below(2) == 0 {
            s.insert(r.below(digits + 1), '.');
        }
        if s == "." {
            continue;
        }
        if r.below(3) == 0 {
            s.push_str(&format!("e{}", r.below(41) as i32 - 20));
        }
        let iv = expr::literal(&s).unwrap_or_else(|e| panic!("{s}: {e}"));
        let exact: DD = s.parse().unwrap();
        let tol = 1e-29 * exact.to_f64().abs();
        assert!(
            contains_dd(iv, exact, tol),
            "literal {s} = {iv} misses {exact}"
        );
        if iv.lo == iv.hi {
            // claimed exact: the decimal value must be that double
            assert!(
                (exact - DD::new(iv.lo)).to_f64().abs() <= tol,
                "literal {s} is not exactly {}",
                iv.lo
            );
            points += 1;
        } else {
            assert_eq!(
                iv.hi,
                iv.lo.next_up().next_up(),
                "literal {s} is wider than two ulps"
            );
            wide += 1;
        }
    }
    assert!(points > 300 && wide > 300, "{points} {wide}");
}

#[test]
fn exact_midpoints_are_exact() {
    let mut r = Rng::new(7);
    let mut some = 0;
    for _ in 0..50_000 {
        let (iv, _) = r.interval(30);
        if let Some(m) = iv.mid_exact() {
            // m - lo == hi - m as real numbers
            assert_eq!(
                DD::from_sum(m, -iv.lo),
                DD::from_sum(iv.hi, -m),
                "{iv} at {m}"
            );
            assert!(iv.lo < m && m < iv.hi);
            some += 1;
        } else if iv.lo < iv.hi {
            // no exact midpoint: then lo + hi is not a double, or half of it is not
            let sum = DD::from_sum(iv.lo, iv.hi);
            assert!(
                sum.lo != 0.0 || sum.hi * 0.5 * 2.0 != sum.hi,
                "{iv} has an exact midpoint"
            );
        }
    }
    assert!(some > 1000);
}
