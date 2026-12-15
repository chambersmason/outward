//! Agreement between the Rust prover and the Python replay.
//!
//! * Both parsers must build the same tree for every case of `tests/fixtures/expr_cases.json`,
//!   reject the same inputs and produce the same derivative trees; the exact Python evaluation
//!   must lie inside the Rust enclosure, and the Python float filter must be bit-identical to
//!   the Rust intervals. The fixture stores the Rust results. This test checks that they are
//!   current (after an intended grammar change, `OUTWARD_BLESS=1 cargo test --test agreement`
//!   rewrites the fixture) and then runs `tests/python/check_fixture.py` on it.
//! * Certificates written by the prover replay in `python/replay.py`, in exact and in fast mode.
//! * Tampered certificates and false statements are rejected by both replays.
//! * The weak-focus template certifies a small problem and fails closed on a perturbed one.
//!
//! The Python halves are skipped, with a message, when no `python3` is on the PATH. Set
//! `OUTWARD_REQUIRE_PYTHON=1` (as CI does) to make that a failure, and `OUTWARD_PYTHON` to
//! choose the interpreter.
use outward::{bnb, expr, Interval};
use serde_json::{json, Value};
use std::process::Command;

fn root() -> String {
    env!("CARGO_MANIFEST_DIR").to_string()
}
fn bits(x: f64) -> String {
    x.to_bits().to_string()
}
fn cases() -> Vec<(&'static str, Vec<&'static str>, String)> {
    let xyz = || vec!["x", "y", "z"];
    let mut v: Vec<(&'static str, Vec<&'static str>, String)> = vec![];
    for s in [
        "x",
        "-x^2",
        "2*x^2*y - 3/4",
        "x/y/z",
        "x-y-z",
        "x/y*z",
        "(x+y)^3*(x-y)",
        "1e2*x",
        ".5*x",
        "5.*x",
        "1.e1+x",
        "0.1",
        "x^0",
        "x^1",
        "--x",
        "-(-x)",
        "x - -y",
        "1/3*x",
        "x/(y^2+1)",
        "(x/y)^3",
        "2^3",
        "1e-3*x",
        "1E+2",
        "0*x",
        "x*0.0",
        "007",
        " x\t+\ny\r",
        "((x))",
        "100000000000000000000",
        "0.30000000000000004",
        "1e400",
        "1e-400*x",
        "x^1000",
        "x^007",
        "-x*-y",
        "x*y*z+x*y+z",
        "(x^2+y^2+z^2)^2/(1+x^2)",
        "x/(y-z)",
        "1/(x*x+1)/(y*y+1)",
        "-(x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100)",
        "0.375",
        "3.5e0",
        "1/3",
        "x^2/y^3",
        "2*(x+1)^5",
        "18446744073709551616*x",
        "0",
        "x-0",
        "x+0*y",
        "4e-1",
        // invalid
        "",
        " ",
        "x+",
        "x y",
        "2x",
        "x^2^3",
        "x^-1",
        "x^2.0",
        "x^(2)",
        "x^1001",
        "x^y",
        "+x",
        "x#",
        "αx",
        "x.",
        ".",
        "1e",
        "1e+",
        "(x",
        "x)",
        "x**2",
        "1e401",
        "1e-401",
        "1,5",
        "x < 0",
        "٣",
        "foo",
        "x^1e2",
        "1e5x",
        "x*",
        "()",
        "x//y",
        "x^",
        "^2",
        "x^1234567",
        "x=1",
        "x|y",
        "1..2",
        "x^+2",
        "x'",
        "X",
        "x\u{a0}+y",
        "1_000",
        "0x10",
        "x^2y",
        "2 3",
        "- ",
        "x--",
        "\"x\"",
    ] {
        v.push((s, xyz(), "expr".into()));
    }
    for s in [
        "x < 1",
        "x <= 0",
        "x > 0",
        "x >= y",
        "x < 0",
        "0 < x",
        "x",
        "x < 0.0",
        "x^2 + y^2 > 1/4",
        "-x >= -y",
        "x <= y*z",
        "x<=0",
        "x>=0",
        "x < 00",
        "x < y < 1",
        "(x < 1)",
        "x <",
        "< x",
        "x = 1",
        "x == 1",
        "x << 1",
        "x <> 1",
        "x =< 1",
        "x < 1 >",
        "x => 1",
        "x >= ",
        "<=",
    ] {
        v.push((s, xyz(), "cond".into()));
    }
    v.push(("2*e+1e1", vec!["e"], "expr".into()));
    v.push(("1e+e", vec!["e"], "expr".into()));
    v.push(("1e", vec!["e"], "expr".into()));
    v.push(("e1+_a*a_1", vec!["e1", "_a", "a_1"], "expr".into()));
    v.push((
        "a+b",
        vec!["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"],
        "expr".into(),
    ));
    v
}
fn lits(e: &expr::Expr, out: &mut Vec<Value>) {
    use expr::Expr::*;
    match e {
        Num(iv, s) => out.push(json!([s, bits(iv.lo), bits(iv.hi)])),
        Int(_) | Var(_) => {}
        Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) => {
            lits(a, out);
            lits(b, out);
        }
        Neg(a) | Pow(a, _) => lits(a, out),
    }
}
fn build_fixture() -> Value {
    let mut out = vec![];
    let nest = |n: usize| format!("{}x{}", "(".repeat(n), ")".repeat(n));
    let mut all: Vec<(String, Vec<String>, String)> = cases()
        .into_iter()
        .map(|(s, v, k)| (s.to_string(), v.iter().map(|x| x.to_string()).collect(), k))
        .collect();
    let xs = vec!["x".to_string()];
    all.push((nest(100), xs.clone(), "expr".into()));
    all.push((nest(101), xs.clone(), "expr".into()));
    all.push((format!("{}x", "-".repeat(100)), xs.clone(), "expr".into()));
    all.push((format!("{}x", "-".repeat(101)), xs.clone(), "expr".into()));
    all.push((
        (0..1500)
            .map(|i| format!("{}*x", i))
            .collect::<Vec<_>>()
            .join("+"),
        xs.clone(),
        "expr".into(),
    ));
    for (src, vars, kind) in all {
        let parsed = if kind == "cond" {
            expr::parse_cond(&src, &vars).map(|c| (c.e, c.strict))
        } else {
            expr::parse(&src, &vars).map(|e| (e, true))
        };
        let mut c = json!({"src": src, "vars": vars, "kind": kind, "ok": parsed.is_ok()});
        if let Ok((e, strict)) = parsed {
            let n = vars.len();
            // a dyadic test box that avoids 0 for the first variables and straddles it for the last
            let bx: Vec<Interval> = (0..n)
                .map(|i| {
                    if i + 1 == n && n > 1 {
                        Interval::new(-0.5, 0.75)
                    } else {
                        Interval::new(0.25 + i as f64, 1.5 + i as f64)
                    }
                })
                .collect();
            let v = expr::eval(&e, &bx);
            let mut l = vec![];
            lits(&e, &mut l);
            c["sexpr"] = json!(expr::sexpr(&e));
            c["strict"] = json!(strict);
            c["diff"] = json!((0..n)
                .map(|i| expr::sexpr(&expr::diff(&e, i)))
                .collect::<Vec<_>>());
            c["lits"] = json!(l);
            c["box"] = json!(bx
                .iter()
                .map(|x| [x.lo.to_string(), x.hi.to_string()])
                .collect::<Vec<_>>());
            c["eval"] = if v.is_nai() {
                Value::Null
            } else {
                json!([bits(v.lo), bits(v.hi)])
            };
            c["grad_eval"] = json!((0..n)
                .map(|i| {
                    let g = expr::eval(&expr::diff(&e, i), &bx);
                    if g.is_nai() {
                        Value::Null
                    } else {
                        json!([bits(g.lo), bits(g.hi)])
                    }
                })
                .collect::<Vec<_>>());
        }
        out.push(c);
    }
    json!(out)
}
fn python() -> Option<String> {
    let candidates = match std::env::var("OUTWARD_PYTHON") {
        Ok(p) => vec![p],
        Err(_) => vec!["python3".to_string()],
    };
    for p in candidates {
        if Command::new(&p)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
        {
            return Some(p);
        }
    }
    assert!(
        std::env::var("OUTWARD_REQUIRE_PYTHON").is_err(),
        "OUTWARD_REQUIRE_PYTHON is set but no Python interpreter was found"
    );
    None
}
#[test]
fn parsers_agree_on_fixture() {
    // long sums are deep trees and the library walks them recursively: use a large stack, as the
    // binaries do
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(parsers_agree_inner)
        .unwrap()
        .join()
        .unwrap();
}
fn parsers_agree_inner() {
    let path = format!("{}/tests/fixtures/expr_cases.json", root());
    let fresh = serde_json::to_string_pretty(&build_fixture()).unwrap() + "\n";
    if std::env::var("OUTWARD_BLESS").is_ok() {
        std::fs::write(&path, &fresh).unwrap();
    }
    let stored = std::fs::read_to_string(&path).expect("fixture missing: run with OUTWARD_BLESS=1");
    assert!(stored == fresh, "tests/fixtures/expr_cases.json is stale: the Rust parser changed (OUTWARD_BLESS=1 rewrites it; then the Python side is re-checked)");
    let v: Value = serde_json::from_str(&stored).unwrap();
    assert!(
        v.as_array()
            .unwrap()
            .iter()
            .filter(|c| c["ok"] == json!(true))
            .count()
            > 60
            && v.as_array()
                .unwrap()
                .iter()
                .filter(|c| c["ok"] == json!(false))
                .count()
                > 60
    );
    let py = match python() {
        Some(p) => p,
        None => {
            eprintln!("python3 not found: Python side of the fixture NOT checked");
            return;
        }
    };
    let o = Command::new(&py)
        .args([
            "-I",
            &format!("{}/tests/python/check_fixture.py", root()),
            &path,
            &format!("{}/python", root()),
        ])
        .output()
        .unwrap();
    assert!(
        o.status.success(),
        "check_fixture.py failed:\n{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
}

fn vars(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}
fn dy(bx: &[(&str, &str)]) -> Vec<Interval> {
    bx.iter()
        .map(|(a, b)| {
            Interval::new(
                expr::parse_dyadic(a).unwrap(),
                expr::parse_dyadic(b).unwrap(),
            )
        })
        .collect()
}
/// prove with the library and return the certificate as the binary would write it
fn certify(
    vs: &[&str],
    bx: &[(&str, &str)],
    conds: Value,
    o: &bnb::Options,
) -> Result<Value, String> {
    let names = vars(vs);
    let groups: Vec<Vec<expr::Cond>> = conds
        .as_array()
        .unwrap()
        .iter()
        .map(|c| match c {
            Value::String(s) => vec![expr::parse_cond(s, &names).unwrap()],
            Value::Array(a) => a
                .iter()
                .map(|s| expr::parse_cond(s.as_str().unwrap(), &names).unwrap())
                .collect(),
            _ => panic!(),
        })
        .collect();
    let p = bnb::Problem::new(names.len(), groups)?;
    let b = dy(bx);
    match bnb::prove(&p, &b, o)? {
        bnb::Outcome::Proven(pr) => {
            assert_eq!(
                bnb::replay(&p, &b, &pr.tree, pr.leaf_tests.as_deref()),
                Ok(pr.leaves),
                "Rust replay of a fresh proof"
            );
            let mut c = json!({"vars": names, "box": bx.iter().map(|(a, b)| [a, b]).collect::<Vec<_>>(), "conds": conds, "tree": pr.tree});
            if let Some(t) = pr.leaf_tests {
                c["leaf_tests"] = json!(t);
            }
            Ok(c)
        }
        bnb::Outcome::Counterexample(x) => Err(format!("counterexample {:?}", x)),
        bnb::Outcome::GaveUp { leaves, .. } => Err(format!("gave up after {} leaves", leaves)),
    }
}
/// The verdict of a replay: the number of leaves, or the error message.
type Verdict = Result<u64, String>;

/// Python replay verdicts for a list of certificates: (exact, fast).
fn py_replay(certs: &[Value]) -> Option<Vec<(Verdict, Verdict)>> {
    let py = python()?;
    let dir = std::env::temp_dir().join(format!(
        "outward_test_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("certs.json");
    std::fs::write(&f, json!(certs).to_string()).unwrap();
    let o = Command::new(&py)
        .args([
            "-I",
            &format!("{}/tests/python/replay_many.py", root()),
            f.to_str().unwrap(),
            &format!("{}/python", root()),
        ])
        .output()
        .unwrap();
    assert!(
        o.status.success(),
        "replay_many.py crashed:\n{}",
        String::from_utf8_lossy(&o.stderr)
    );
    let v: Value = serde_json::from_slice(&o.stdout).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let one = |x: &Value| -> Result<u64, String> {
        x.as_u64().ok_or(x.as_str().unwrap_or("?").to_string())
    };
    Some(
        v.as_array()
            .unwrap()
            .iter()
            .map(|p| (one(&p[0]), one(&p[1])))
            .collect(),
    )
}
const MOTZKIN: &str = "-(x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100)";
#[test]
fn prove_and_replay_round_trip() {
    let nat = bnb::Options::natural();
    let mv = bnb::Options::default();
    let b2 = [("-2", "2"), ("-2", "2")];
    let mut certs = vec![];
    // natural test only: no leaf_tests field (80,948 leaves)
    let c = certify(&["x", "y"], &b2, json!([MOTZKIN]), &nat).unwrap();
    assert!(c.get("leaf_tests").is_none());
    assert_eq!(c["tree"].as_str().unwrap().matches('L').count(), 80948);
    certs.push(c);
    let c = certify(&["x", "y"], &b2, json!([MOTZKIN]), &mv).unwrap();
    let n_mv = c["tree"].as_str().unwrap().matches('L').count();
    assert!(
        n_mv < 2000,
        "mean-value test should need far fewer leaves, got {}",
        n_mv
    );
    certs.push(c);
    // rational function, relation syntax, several conditions, a degenerate (zero-width) coordinate
    certs.push(
        certify(
            &["x", "y", "t"],
            &[("0", "4"), ("-1", "1"), ("3/8", "3/8")],
            json!(["x/(1+x^2) <= 1/2 + 1/64", "y^3 - y < 1/2", "t*x*y > -2"]),
            &mv,
        )
        .unwrap(),
    );
    // alternatives: on [-1,1]^2, x < 1/2 or y^2 - x < 0 (the second is needed where x >= 1/2 ...
    // but fails for small x)
    certs.push(
        certify(
            &["x", "y"],
            &[("-1", "1"), ("-1/2", "1/2")],
            json!([["x < 1/2", "y^2 - x < 0"]]),
            &nat,
        )
        .unwrap(),
    );
    certs.push(
        certify(
            &["x", "y"],
            &[("-1", "1"), ("-1/2", "1/2")],
            json!([["x < 1/2", "y^2 - x < 0"], "x*y < 1"]),
            &mv,
        )
        .unwrap(),
    );
    // region {eps >= 0}: eps*(x^2 - 2) <= 0, non-strict because of eps = 0
    certs.push(
        certify(
            &["x", "eps"],
            &[("-1", "1"), ("0", "1")],
            json!(["eps*(x^2 - 2) <= 0"]),
            &nat,
        )
        .unwrap(),
    );
    // 12 variables: split digits beyond 9
    let names: Vec<String> = (0..12).map(|i| format!("v{}", i)).collect();
    let nr: Vec<&str> = names.iter().map(|s| s.as_str()).collect();
    let sum = names
        .iter()
        .map(|v| format!("{}^2", v))
        .collect::<Vec<_>>()
        .join(" + ");
    let c = certify(
        &nr,
        &vec![("-1", "1"); 12],
        json!([
            format!("{} - 12 - 1/2 + v11 < 1", sum),
            format!("v10*v11 - v10^2 < 1/2 + 0*({})", sum)
        ]),
        &mv,
    )
    .unwrap();
    let t = c["tree"].as_str().unwrap();
    assert!(
        t.contains('a') || t.contains('b'),
        "expected splits of variables 10 / 11, got {}",
        t
    );
    certs.push(c);
    // multi-threaded search gives the same certificate
    let c1 = certify(&["x", "y"], &b2, json!([MOTZKIN]), &mv).unwrap();
    let c2 = certify(
        &["x", "y"],
        &b2,
        json!([MOTZKIN]),
        &bnb::Options {
            threads: 3,
            ..mv.clone()
        },
    )
    .unwrap();
    assert_eq!(c1, c2, "certificate must not depend on the thread count");
    let c3 = certify(
        &["x", "y"],
        &b2,
        json!([MOTZKIN]),
        &bnb::Options {
            threads: 2,
            ..nat.clone()
        },
    )
    .unwrap();
    assert_eq!(c3, certs[0]);
    match py_replay(&certs) {
        None => eprintln!("python3 not found: Python replay NOT checked"),
        Some(res) => {
            for (i, (exact, fast)) in res.iter().enumerate() {
                let n = certs[i]["tree"].as_str().unwrap().matches('L').count() as u64;
                assert_eq!(exact, &Ok(n), "exact Python replay of certificate {}", i);
                assert_eq!(fast, &Ok(n), "fast Python replay of certificate {}", i);
            }
        }
    }
}
#[test]
fn false_claims_are_rejected() {
    let nat = bnb::Options::natural();
    let mv = bnb::Options::default();
    // the prover finds rigorous counterexamples / gives up, never "proves"
    for o in [&nat, &mv] {
        assert!(certify(&["x"], &[("-2", "2")], json!(["x^2 - 1"]), o)
            .unwrap_err()
            .starts_with("counterexample"));
        assert!(
            certify(
                &["x", "y"],
                &[("-2", "2"), ("-2", "2")],
                json!(["-(x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1)"]),
                &bnb::Options {
                    max_leaves: 20000,
                    ..o.clone()
                }
            )
            .is_err(),
            "Motzkin has zeros: not < 0"
        );
        assert!(certify(
            &["x"],
            &[("-1", "1")],
            json!(["x^2 < 0"]),
            &bnb::Options {
                max_leaves: 2000,
                ..o.clone()
            }
        )
        .is_err());
        // x*(1/x) - 2 < 0 is false as a claim on a box containing x = 0 (undefined there): must not
        // be proven
        assert!(certify(
            &["x"],
            &[("-1", "1")],
            json!(["x/x - 2"]),
            &bnb::Options {
                max_leaves: 2000,
                ..o.clone()
            }
        )
        .is_err());
        // pre-release bug: 0 * (1/x) - 1 on a box containing 0 used to be provable in Rust (NaN
        // products dropped)
        assert!(certify(
            &["x"],
            &[("-1", "1")],
            json!(["0*(1/x) - 1"]),
            &bnb::Options {
                max_leaves: 2000,
                ..o.clone()
            }
        )
        .is_err());
        assert!(certify(
            &["x"],
            &[("0", "1")],
            json!([["x < 1/2", "x > 1/2"]]),
            &bnb::Options {
                max_leaves: 2000,
                ..o.clone()
            }
        )
        .is_err());
    }
    // empty box and too many variables are errors, a point box is fine
    let p = bnb::Problem::all_negative(1, &[expr::parse("x - 1", &vars(&["x"])).unwrap()]).unwrap();
    assert!(bnb::prove(&p, &[Interval::new(1.0, 0.0)], &nat).is_err());
    assert!(matches!(
        bnb::prove(&p, &[Interval::point(0.5)], &nat),
        Ok(bnb::Outcome::Proven(_))
    ));
    assert!(!matches!(
        bnb::prove(&p, &[Interval::point(1.0)], &nat),
        Ok(bnb::Outcome::Proven(_))
    ));
    assert!(matches!(
        bnb::prove(&p, &[Interval::point(2.0)], &nat),
        Ok(bnb::Outcome::Counterexample(_))
    ));
    assert!(bnb::Problem::all_negative(37, &[]).is_err());
    // tampered certificates
    let good_nat = certify(
        &["x", "y"],
        &[("-2", "2"), ("-2", "2")],
        json!(["x - x^2 < 1/2", "x*y < 4 + 1/8"]),
        &nat,
    )
    .unwrap();
    let good_mv = certify(
        &["x", "y"],
        &[("-2", "2"), ("-2", "2")],
        json!([MOTZKIN]),
        &mv,
    )
    .unwrap();
    let tree = good_mv["tree"].as_str().unwrap().to_string();
    let lt = good_mv["leaf_tests"].as_str().unwrap().to_string();
    let with = |base: &Value, k: &str, v: Value| {
        let mut c = base.clone();
        c[k] = v;
        c
    };
    let bad = vec![
        with(&good_mv, "tree", json!("L")), // one leaf for the whole box
        with(&good_mv, "tree", json!(tree[..tree.len() - 1].to_string())), // tree ends early
        with(&good_mv, "tree", json!(format!("{}L", tree))), // trailing symbol
        with(&good_mv, "tree", json!(tree.replacen('1', "0", 1))), // a different split
        with(&good_mv, "leaf_tests", json!(lt.replace('1', "0"))), // pretend the natural test was enough
        with(
            &good_mv,
            "leaf_tests",
            json!(lt[..lt.len() - 1].to_string()),
        ),
        with(&good_mv, "leaf_tests", json!(format!("{}0", lt))),
        with(&good_mv, "leaf_tests", json!(lt.replacen('1', "3", 1))), // alternative that does not exist
        with(&good_mv, "box", json!([["-2", "2"], ["-2", "4"]])),      // a bigger box
        with(
            &good_mv,
            "conds",
            json!(["-(x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 - 1/100)"]),
        ), // a false statement
        with(
            &good_mv,
            "conds",
            json!([MOTZKIN.replace("1/100", "1/1000")]),
        ), // a stronger statement than was proven
        with(&good_nat, "conds", json!(["x - x^2 < 1/2", "x*y < 4"])), // false on the boundary (x*y = 4 at a corner)
        with(&good_nat, "tree", json!("L")),
        with(
            &good_nat,
            "tree",
            json!(good_nat["tree"].as_str().unwrap().replace('L', "M")),
        ),
        with(&good_nat, "box", json!([["-2", "2"], ["2", "-2"]])), // empty box
        with(&good_nat, "vars", json!(["x", "x"])),
    ];
    let names = vars(&["x", "y"]);
    for (i, c) in bad.iter().enumerate() {
        // Rust replay
        let parsed = (|| -> Result<usize, String> {
            let vs: Vec<String> = c["vars"]
                .as_array()
                .unwrap()
                .iter()
                .map(|x| x.as_str().unwrap().to_string())
                .collect();
            expr::check_vars(&vs)?;
            let groups = c["conds"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| Ok(vec![expr::parse_cond(s.as_str().unwrap(), &names)?]))
                .collect::<Result<Vec<_>, String>>()?;
            let p = bnb::Problem::new(2, groups)?;
            let b: Vec<Interval> = c["box"]
                .as_array()
                .unwrap()
                .iter()
                .map(|p| {
                    Interval::new(
                        expr::parse_dyadic(p[0].as_str().unwrap()).unwrap(),
                        expr::parse_dyadic(p[1].as_str().unwrap()).unwrap(),
                    )
                })
                .collect();
            bnb::replay(
                &p,
                &b,
                c["tree"].as_str().unwrap(),
                c["leaf_tests"].as_str(),
            )
        })();
        assert!(
            parsed.is_err(),
            "Rust replay accepted tampered certificate {}",
            i
        );
    }
    let mut all = bad.clone();
    all.push(good_nat.clone());
    all.push(good_mv.clone());
    if let Some(res) = py_replay(&all) {
        for (i, (exact, fast)) in res.iter().enumerate() {
            if i < bad.len() {
                assert!(
                    exact.is_err() && fast.is_err(),
                    "Python replay accepted tampered certificate {}: {:?} {:?}",
                    i,
                    exact,
                    fast
                );
            } else {
                assert!(
                    exact.is_ok() && fast.is_ok(),
                    "Python replay rejected a good certificate: {:?} {:?}",
                    exact,
                    fast
                );
            }
        }
    } else {
        eprintln!("python3 not found: Python replay NOT checked");
    }
}
#[test]
fn undefined_expressions_are_never_proven() {
    // (1/x)^0 - 2 is undefined at x = 0. Its symbolic derivative is 0, so a mean value test that
    // looked only at the gradient and at the expansion point x = 1 would accept the whole box [-1,
    // 3]. Both replays must reject it.
    let cert = |conds: Value, lt: Option<&str>| {
        let mut c = json!({"vars": ["x"], "box": [["-1", "3"]], "conds": conds, "tree": "L"});
        if let Some(t) = lt {
            c["leaf_tests"] = json!(t);
        }
        c
    };
    let certs = vec![
        cert(json!(["(1/x)^0 - 2 < 0"]), Some("1")),
        cert(json!(["(1/x)^0 - 2 < 0"]), None),
        cert(json!(["0*(1/x) - 1 < 0"]), Some("1")),
        cert(json!(["x^0 - 2 < 0"]), Some("1")),
        cert(json!(["x^0 - 2 < 0"]), None),
    ];
    let names = vars(&["x"]);
    let b = [Interval::new(-1.0, 3.0)];
    for (i, c) in certs.iter().enumerate() {
        let p = bnb::Problem::new(
            1,
            vec![vec![expr::parse_cond(
                c["conds"][0].as_str().unwrap(),
                &names,
            )
            .unwrap()]],
        )
        .unwrap();
        let r = bnb::replay(&p, &b, "L", c["leaf_tests"].as_str());
        assert_eq!(
            r.is_ok(),
            i >= 3,
            "Rust replay of certificate {}: {:?}",
            i,
            r
        );
        // and the prover does not prove the undefined ones
        if i < 3 {
            for o in [bnb::Options::natural(), bnb::Options::default()] {
                assert!(
                    !matches!(
                        bnb::prove(
                            &p,
                            &b,
                            &bnb::Options {
                                max_leaves: 2000,
                                ..o
                            }
                        )
                        .unwrap(),
                        bnb::Outcome::Proven(_)
                    ),
                    "prover accepted certificate {}",
                    i
                );
            }
        }
    }
    if let Some(res) = py_replay(&certs) {
        for (i, (exact, fast)) in res.iter().enumerate() {
            assert_eq!(
                (exact.is_ok(), fast.is_ok()),
                (i >= 3, i >= 3),
                "Python replay of certificate {}: {:?} {:?}",
                i,
                exact,
                fast
            );
        }
    } else {
        eprintln!("python3 not found: Python replay NOT checked");
    }
}
#[test]
fn focus_template_certifies_and_fails_closed() {
    // a failed Krawczyk test must not print a result line
    let Some(py) = python() else {
        eprintln!("python3 not found: skipped");
        return;
    };
    let o = Command::new(&py)
        .args([
            "-I",
            &format!("{}/tests/python/check_focus.py", root()),
            &format!("{}/python/focus_template.py", root()),
            &format!("{}/tests/fixtures/focus_order2_problem.py", root()),
        ])
        .output()
        .unwrap();
    assert!(
        o.status.success(),
        "check_focus.py failed:\n{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
}
