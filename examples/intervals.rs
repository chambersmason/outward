//! A tour of the building blocks: intervals, exact literals, double-double numbers and
//! derivatives.
//!
//! ```text
//! cargo run --example intervals
//! ```

use outward::{expr, Ad, Interval, DD};

fn main() {
    // 1. Doubles round; intervals enclose.
    let sum = Interval::point(0.1) + Interval::point(0.2);
    println!("0.1 + 0.2 as doubles      = {:?}", 0.1 + 0.2);
    println!("0.1 + 0.2 as intervals    = {}", sum);
    assert!(sum.contains(0.1 + 0.2));

    // 2. `Interval::point(0.1)` is the double nearest to 1/10. The real number 1/10 is not a
    //    double, so a decimal literal becomes a one-ulp-wide enclosure.
    let tenth = expr::literal("0.1").unwrap();
    println!("the real number 1/10 is in {}", tenth);
    assert!(tenth.lo < tenth.hi);

    // 3. The range of an expression over a box. Even powers know they are non-negative.
    let vars = ["x".to_string(), "y".to_string()];
    let e = expr::parse("x^2 - x*y + y^4", &vars).unwrap();
    let bx = [Interval::new(-1.0, 2.0), Interval::new(-1.0, 1.0)];
    println!(
        "x^2 - x*y + y^4 on [-1,2] x [-1,1] is in {}",
        expr::eval(&e, &bx)
    );

    // 4. Undefined operations are poison: nothing can be concluded from them.
    let q = Interval::point(1.0) / Interval::new(-1.0, 1.0);
    println!("1 / [-1, 1]               = {}", q);
    assert!(q.is_nai() && !q.is_negative() && !q.is_positive());

    // 5. Double-double numbers keep about 32 digits (not rigorous, but precise).
    let third = DD::ONE / DD::new(3.0);
    println!("1/3 in double-double      = {}", third);

    // 6. Forward-mode derivatives over any scalar, here double-double: d/dx x^3 at x = 1/3.
    let x = Ad::<DD, 1>::var(third, 0);
    let cube = x * x * x;
    println!("d/dx x^3 at 1/3           = {}", cube.g[0]);
    assert!((cube.g[0] - third).to_f64().abs() < 1e-31);
}
