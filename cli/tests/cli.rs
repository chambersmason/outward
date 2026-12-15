//! End-to-end tests of the `outward` binary: prove, verify, the exact Python replay, exit codes,
//! and `assemble` with the weak-focus template.
//!
//! The steps that need Python are skipped, with a message, when no `python3` is on the PATH,
//! unless `OUTWARD_REQUIRE_PYTHON` is set (see `tests/agreement.rs` in the library).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn outward(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_outward"))
        .args(args)
        .output()
        .expect("the outward binary runs")
}

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the cli crate lives in the repository")
        .to_path_buf()
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("outward_cli_{}_{}", std::process::id(), name));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn python() -> Option<String> {
    let p = std::env::var("OUTWARD_PYTHON").unwrap_or_else(|_| "python3".to_string());
    let found = Command::new(&p)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    assert!(
        found || std::env::var("OUTWARD_REQUIRE_PYTHON").is_err(),
        "OUTWARD_REQUIRE_PYTHON is set but no Python interpreter was found"
    );
    found.then_some(p)
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

#[test]
fn prove_verify_and_replay() {
    let dir = scratch("prove");
    for (spec, flags) in [
        ("motzkin.json", vec![]),
        ("motzkin.json", vec!["--threads", "2"]),
        ("region.json", vec![]),
        ("region.json", vec!["--natural", "--max-leaves", "500000"]),
    ] {
        let spec_path = repo().join("examples/specs").join(spec);
        let cert = dir.join(format!("{}{}.cert.json", spec, flags.len()));
        let mut args = vec!["prove", spec_path.to_str().unwrap(), cert.to_str().unwrap()];
        args.extend(&flags);
        let o = outward(&args);
        assert_eq!(o.status.code(), Some(0), "{}", text(&o));
        assert!(text(&o).contains("PROVEN"));
        let o = outward(&["verify", cert.to_str().unwrap()]);
        assert_eq!(o.status.code(), Some(0), "{}", text(&o));
        assert!(text(&o).contains("VERIFIED"));
        let Some(py) = python() else {
            eprintln!("python3 not found: exact replay NOT checked");
            continue;
        };
        for fast in [false, true] {
            let mut cmd = Command::new(&py);
            cmd.arg("-I").arg(repo().join("python/replay.py"));
            if fast {
                cmd.arg("--fast");
            }
            let o = cmd.arg(&cert).output().unwrap();
            assert_eq!(o.status.code(), Some(0), "{}", text(&o));
            assert!(text(&o).contains("PROVEN"));
        }
    }
    // a tampered certificate is rejected by both checkers
    let good = std::fs::read_to_string(dir.join("motzkin.json0.cert.json")).unwrap();
    let bad = dir.join("tampered.json");
    std::fs::write(&bad, good.replace("1/100", "1/1000")).unwrap();
    let o = outward(&["verify", bad.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(text(&o).contains("REJECTED"));
    if let Some(py) = python() {
        let o = Command::new(&py)
            .arg("-I")
            .arg(repo().join("python/replay.py"))
            .arg(&bad)
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(1), "{}", text(&o));
        assert!(text(&o).contains("REJECTED"));
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn exit_codes() {
    let dir = scratch("codes");
    let run = |spec: &str, flags: &[&str]| -> (Option<i32>, String, bool) {
        let spec_path = dir.join("spec.json");
        let cert = dir.join("cert.json");
        let _ = std::fs::remove_file(&cert);
        std::fs::write(&spec_path, spec).unwrap();
        let mut args = vec!["prove", spec_path.to_str().unwrap(), cert.to_str().unwrap()];
        args.extend(flags);
        let o = outward(&args);
        (o.status.code(), text(&o), cert.exists())
    };
    // false: a rigorous counterexample, and no certificate
    let (code, out, written) = run(
        r#"{"vars": ["x"], "box": [["-2", "2"]], "conds": ["x^2 < 1"]}"#,
        &[],
    );
    assert!(
        code == Some(1) && out.contains("COUNTEREXAMPLE") && !written,
        "{out}"
    );
    // true, but with equality everywhere, which interval arithmetic cannot see: gives up
    let (code, out, written) = run(
        r#"{"vars": ["x"], "box": [["-1", "1"]], "conds": ["x*x - x^2 <= 0"]}"#,
        &["--max-leaves", "1000"],
    );
    assert!(
        code == Some(2) && out.contains("GAVE UP") && !written,
        "{out}"
    );
    // bad input: a box endpoint that is not dyadic, an unknown variable, an unknown flag
    for spec in [
        r#"{"vars": ["x"], "box": [["0", "0.1"]], "conds": ["x < 1"]}"#,
        r#"{"vars": ["x"], "box": [["0", "1"]], "conds": ["y < 1"]}"#,
        r#"{"vars": ["x"], "box": [["0", "1"]], "conds": []}"#,
        r#"not json"#,
    ] {
        let (code, out, written) = run(spec, &[]);
        assert!(code == Some(3) && !written, "{spec}: {out}");
    }
    let (code, _, _) = run(
        r#"{"vars": ["x"], "box": [[0, 1]], "conds": ["x < 2"]}"#,
        &["--frobnicate"],
    );
    assert_eq!(code, Some(3));
    // integer endpoints are accepted
    let (code, _, written) = run(
        r#"{"vars": ["x"], "box": [[0, 1]], "conds": ["x < 2"]}"#,
        &[],
    );
    assert!(code == Some(0) && written);
    assert_eq!(outward(&[]).status.code(), Some(3));
    assert_eq!(outward(&["help"]).status.code(), Some(0));
    assert!(text(&outward(&["--version"])).starts_with("outward "));
    let _ = std::fs::remove_dir_all(dir);
}

fn assemble(problem: &Path, name: &str) -> Option<(Output, PathBuf)> {
    let py = python()?;
    let dir = scratch(name);
    let o = outward(&[
        "assemble",
        repo().join("python/focus_template.py").to_str().unwrap(),
        problem.to_str().unwrap(),
        dir.to_str().unwrap(),
        "--python",
        &py,
    ]);
    Some((o, dir))
}

#[test]
fn assemble_certifies_and_fails_closed() {
    let problem = repo().join("tests/fixtures/focus_order2_problem.py");
    let Some((o, dir)) = assemble(&problem, "focus2") else {
        eprintln!("python3 not found: skipped");
        return;
    };
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let result = std::fs::read_to_string(dir.join("result.json")).unwrap();
    assert_eq!(
        result.trim(),
        r#"{"certified": true, "weak_focus_order": 2}"#
    );
    assert!(dir.join("run.py").exists() && dir.join("output.txt").exists());
    // the same problem with the centre moved away from the zero: the stale result must go
    let shifted = dir.join("shifted.py");
    let text_in = std::fs::read_to_string(&problem).unwrap();
    let moved = text_in.replace(
        "0.58113883008418966599944677221635926685977756966260841342875242639629",
        "0.5811388301",
    );
    assert_ne!(moved, text_in);
    std::fs::write(&shifted, moved).unwrap();
    let o = outward(&[
        "assemble",
        repo().join("python/focus_template.py").to_str().unwrap(),
        shifted.to_str().unwrap(),
        dir.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(text(&o).contains("NOT CERTIFIED") && !dir.join("result.json").exists());
    let _ = std::fs::remove_dir_all(dir);
}

/// The order-13 certificate takes about ten seconds: `cargo test -- --ignored` runs it.
#[test]
#[ignore = "slow (about 10 s); run with --ignored"]
fn order13_certificate() {
    let problem = repo().join("examples/order13/problem.py");
    let Some((o, dir)) = assemble(&problem, "order13") else {
        eprintln!("python3 not found: skipped");
        return;
    };
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let result = std::fs::read_to_string(dir.join("result.json")).unwrap();
    assert_eq!(
        result.trim(),
        r#"{"certified": true, "weak_focus_order": 13}"#
    );
    let _ = std::fs::remove_dir_all(dir);
}
