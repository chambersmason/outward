//! `outward`: command-line prover and certificate tools.
//!
//! ```text
//! outward prove <spec.json> <cert.json> [options]     prove a statement, write a certificate
//! outward verify <cert.json>...                       re-check certificates (double intervals)
//! outward assemble <template.py> <problem.py> <dir>   build and run a certificate script
//! ```
//!
//! Run `outward help` for the details. The authoritative check of a certificate is the exact
//! replay, `python3 python/replay.py cert.json`; `outward verify` is the quick one.

use outward::bnb::{Options, Outcome, Split};
use outward::certificate::{Certificate, Statement};
use serde_json::Value;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const HELP: &str = "\
outward: rigorous proofs of inequalities on boxes, with replayable certificates

USAGE
  outward prove <spec.json> <cert.json> [options]
  outward verify <cert.json>...
  outward assemble <template.py> <problem.py> <out-dir> [--timeout SECS] [--python CMD] [--no-run]
  outward help | --version

PROVE
  The spec is a JSON object:
    {\"vars\": [\"x\", \"eps\"],
     \"box\": [[\"-2\", \"2\"], [\"0\", \"1/8\"]],
     \"conds\": [\"x^4 - x^2 < 1\", [\"x < 1/2\", \"eps*x - x^2 <= 0\"]]}
  Box endpoints are dyadic rationals as strings (\"-2\", \"0.375\", \"3/8\") or JSON integers.
  Every entry of conds must hold on the whole box. An entry is a relation (a < b, a <= b,
  a > b, a >= b), an expression e meaning e < 0, or a list of alternatives of which at least
  one holds at each point. Expressions: numbers, variables, + - * /, ^ with an integer
  exponent, parentheses. No implicit multiplication.
  Optional keys: max_leaves, max_depth, mean_value, split, threads. Flags override them:
    --natural          natural interval extension only (no mean value test, width splitting)
    --split RULE       width | smear
    --threads N        search in parallel; the certificate does not depend on N
    --max-leaves N     give up after N leaves            (default 2000000)
    --max-depth N      give up at bisection depth N      (default 60)
  Exit status: 0 proven (certificate written), 1 counterexample found, 2 gave up, 3 bad input.

VERIFY
  Re-checks certificates in outward-rounded double intervals. This is rigorous but shares code
  with the prover. The independent check, in exact rational arithmetic, is
    python3 python/replay.py <cert.json>
  Exit status: 0 all verified, 1 a certificate was rejected, 3 bad input.

ASSEMBLE
  Substitutes a problem file into a certificate template (python/focus_template.py), writes
  <out-dir>/run.py, runs it with `python3 -I` and saves its output to <out-dir>/output.txt.
  If the script exits with status 0 and its last line is a JSON object, that line is written to
  <out-dir>/result.json; otherwise a stale result.json is removed.
  Exit status: 0 certified, 1 not certified, 3 bad input.
";

fn fail(msg: &str) -> ! {
    eprintln!("outward: {}", msg);
    std::process::exit(3)
}

fn read_json(path: &str) -> Value {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| fail(&format!("{}: {}", path, e)));
    serde_json::from_str(&text).unwrap_or_else(|e| fail(&format!("{}: {}", path, e)))
}

/// The statement part of a spec or certificate: (vars, bounds, conds).
type Parts = (Vec<String>, Vec<(String, String)>, Vec<Vec<String>>);

fn parts(v: &Value) -> Result<Parts, String> {
    let strings = |x: &Value, what: &str| -> Result<Vec<String>, String> {
        x.as_array()
            .ok_or(format!("{} must be a list", what))?
            .iter()
            .map(|s| {
                s.as_str()
                    .map(str::to_string)
                    .ok_or(format!("{} must contain strings", what))
            })
            .collect()
    };
    let vars = strings(&v["vars"], "\"vars\"")?;
    let endpoint = |x: &Value| -> Result<String, String> {
        match x {
            Value::String(s) => Ok(s.clone()),
            Value::Number(n) if n.is_i64() || n.is_u64() => Ok(n.to_string()),
            _ => Err(format!(
                "box endpoint {} must be a string such as \"-2\", \"0.375\" or \"3/8\", or an integer",
                x
            )),
        }
    };
    let bounds = v["box"]
        .as_array()
        .ok_or("\"box\" must be a list of [lo, hi]")?
        .iter()
        .map(|p| {
            let p = p
                .as_array()
                .filter(|p| p.len() == 2)
                .ok_or("each box entry must be [lo, hi]")?;
            Ok((endpoint(&p[0])?, endpoint(&p[1])?))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let conds = v["conds"]
        .as_array()
        .ok_or("\"conds\" must be a list")?
        .iter()
        .map(|c| match c {
            Value::String(s) => Ok(vec![s.clone()]),
            Value::Array(_) => strings(c, "a list of alternatives"),
            _ => Err("each condition must be a string or a list of strings".to_string()),
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok((vars, bounds, conds))
}

/// Splits arguments into positionals and `--flag [value]` pairs.
fn split_args(
    args: &[String],
    with_value: &[&str],
    bare: &[&str],
) -> (Vec<String>, Vec<(String, String)>) {
    let (mut pos, mut flags) = (vec![], vec![]);
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if with_value.contains(&a.as_str()) {
            let v = args
                .get(i + 1)
                .unwrap_or_else(|| fail(&format!("{} needs a value", a)));
            flags.push((a.clone(), v.clone()));
            i += 1;
        } else if bare.contains(&a.as_str()) {
            flags.push((a.clone(), String::new()));
        } else if a.starts_with("--") {
            fail(&format!("unknown option {} (try `outward help`)", a));
        } else {
            pos.push(a.clone());
        }
        i += 1;
    }
    (pos, flags)
}

fn prove(args: &[String]) -> i32 {
    let (pos, flags) = split_args(
        args,
        &["--split", "--threads", "--max-leaves", "--max-depth"],
        &["--natural"],
    );
    if pos.len() != 2 {
        fail("usage: outward prove <spec.json> <cert.json> [options]");
    }
    let spec = read_json(&pos[0]);
    let (vars, bounds, conds) = parts(&spec).unwrap_or_else(|e| fail(&e));
    let statement = Statement::from_parts(vars, bounds, conds).unwrap_or_else(|e| fail(&e));
    let flag = |name: &str| {
        flags
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.clone())
    };
    let number = |name: &str, key: &str, default: usize| -> usize {
        match flag(name) {
            Some(v) => v
                .parse()
                .unwrap_or_else(|_| fail(&format!("{} needs a number", name))),
            None => spec[key].as_u64().map(|x| x as usize).unwrap_or(default),
        }
    };
    let natural = flag("--natural").is_some() || spec["mean_value"].as_bool() == Some(false);
    let base = if natural {
        Options::natural()
    } else {
        Options::default()
    };
    let split = match flag("--split")
        .or(spec["split"].as_str().map(str::to_string))
        .as_deref()
    {
        Some("width") => Split::Width,
        Some("smear") => Split::Smear,
        None => base.split,
        Some(x) => fail(&format!("unknown split rule {}", x)),
    };
    let options = Options {
        max_leaves: number("--max-leaves", "max_leaves", base.max_leaves),
        max_depth: number("--max-depth", "max_depth", base.max_depth),
        threads: number("--threads", "threads", 1).max(1),
        split,
        ..base
    };
    let t = Instant::now();
    match statement.prove(&options).unwrap_or_else(|e| fail(&e)) {
        Outcome::Proven(p) => {
            eprintln!(
                "PROVEN with {} leaves in {:.2} s ({} by the mean value test, depth {})",
                p.leaves,
                t.elapsed().as_secs_f64(),
                p.mean_value_leaves,
                p.max_depth
            );
            let json = statement.certificate(&p).to_json() + "\n";
            // write to a temporary file first: an interrupted run must not leave half a certificate
            let tmp = format!("{}.tmp{}", pos[1], std::process::id());
            std::fs::write(&tmp, &json)
                .and_then(|_| std::fs::rename(&tmp, &pos[1]))
                .unwrap_or_else(|e| fail(&format!("{}: {}", pos[1], e)));
            eprintln!("certificate written to {} ({} bytes)", pos[1], json.len());
            0
        }
        Outcome::Counterexample(p) => {
            eprintln!(
                "COUNTEREXAMPLE (rigorous): a condition fails at {}",
                statement
                    .vars()
                    .iter()
                    .zip(&p)
                    .map(|(v, x)| format!("{} = {}", v, x))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            1
        }
        Outcome::GaveUp { leaves, worst } => {
            eprintln!(
                "GAVE UP after {} leaves; undecided box {}",
                leaves,
                worst
                    .iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(" x ")
            );
            2
        }
    }
}

fn verify(args: &[String]) -> i32 {
    let (pos, _) = split_args(args, &[], &[]);
    if pos.is_empty() {
        fail("usage: outward verify <cert.json>...");
    }
    let mut status = 0;
    for path in &pos {
        let v = read_json(path);
        let result = parts(&v).and_then(|(vars, bounds, conds)| {
            let tree = v["tree"]
                .as_str()
                .ok_or("certificate has no \"tree\"")?
                .to_string();
            let leaf_tests = match &v["leaf_tests"] {
                Value::Null => None,
                Value::String(s) => Some(s.clone()),
                _ => return Err("\"leaf_tests\" must be a string".to_string()),
            };
            let t = Instant::now();
            let cert = Certificate {
                vars,
                bounds,
                conds,
                tree,
                leaf_tests,
            };
            cert.verify().map(|n| (n, t.elapsed().as_secs_f64()))
        });
        match result {
            Ok((n, secs)) => println!("{}: VERIFIED, {} leaves in {:.2} s", path, n, secs),
            Err(e) => {
                println!("{}: REJECTED ({})", path, e);
                status = 1;
            }
        }
    }
    status
}

fn assemble(args: &[String]) -> i32 {
    let (pos, flags) = split_args(args, &["--timeout", "--python"], &["--no-run"]);
    if pos.len() != 3 {
        fail("usage: outward assemble <template.py> <problem.py> <out-dir> [--timeout SECS] [--python CMD] [--no-run]");
    }
    let flag = |name: &str| {
        flags
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.clone())
    };
    let read =
        |p: &str| std::fs::read_to_string(p).unwrap_or_else(|e| fail(&format!("{}: {}", p, e)));
    let (template, problem) = (read(&pos[0]), read(&pos[1]));
    if !template.contains("__PROBLEM__") {
        fail(&format!("{} has no __PROBLEM__ placeholder", pos[0]));
    }
    let title = problem
        .lines()
        .find_map(|l| l.strip_prefix("TITLE = "))
        .map(|s| s.trim().trim_matches(|c| c == '"' || c == '\'').to_string())
        .unwrap_or_else(|| "certificate".to_string());
    let script = template
        .replace("__PROBLEM__", &problem)
        .replace("__TITLE__", &title);
    let dir = Path::new(&pos[2]);
    std::fs::create_dir_all(dir).unwrap_or_else(|e| fail(&format!("{}: {}", pos[2], e)));
    let run_path = dir.join("run.py");
    std::fs::write(&run_path, script)
        .unwrap_or_else(|e| fail(&format!("{}: {}", run_path.display(), e)));
    println!("wrote {}", run_path.display());
    if flag("--no-run").is_some() {
        return 0;
    }
    let limit: u64 = flag("--timeout")
        .map(|v| {
            v.parse()
                .unwrap_or_else(|_| fail("--timeout needs a number of seconds"))
        })
        .unwrap_or(600);
    let python = flag("--python").unwrap_or_else(|| "python3".to_string());
    let out_path = dir.join("output.txt");
    let result_path = dir.join("result.json");
    // a result from an earlier run must not survive a failed one
    let _ = std::fs::remove_file(&result_path);
    let out_file = std::fs::File::create(&out_path)
        .unwrap_or_else(|e| fail(&format!("{}: {}", out_path.display(), e)));
    let t = Instant::now();
    let mut child = Command::new(&python)
        .arg("-I")
        .arg(&run_path)
        .stdout(Stdio::from(out_file))
        .spawn()
        .unwrap_or_else(|e| fail(&format!("cannot run {}: {}", python, e)));
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) if t.elapsed() > Duration::from_secs(limit) => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(20)),
            Err(e) => fail(&format!("waiting for {}: {}", python, e)),
        }
    };
    let secs = t.elapsed().as_secs_f64();
    let output = std::fs::read_to_string(&out_path).unwrap_or_default();
    print!("{}", output);
    let Some(status) = status else {
        println!("NOT CERTIFIED: run.py did not finish within {} s", limit);
        return 1;
    };
    let last = output
        .lines()
        .rev()
        .find(|l| !l.trim().is_empty())
        .unwrap_or("");
    let is_object = serde_json::from_str::<Value>(last)
        .map(|v| v.is_object())
        .unwrap_or(false);
    if status.success() && is_object {
        std::fs::write(&result_path, format!("{}\n", last))
            .unwrap_or_else(|e| fail(&format!("{}: {}", result_path.display(), e)));
        println!(
            "certified in {:.1} s; result written to {}",
            secs,
            result_path.display()
        );
        0
    } else {
        println!(
            "NOT CERTIFIED: run.py exited with {} after {:.1} s; no result written",
            status, secs
        );
        1
    }
}

fn run() -> i32 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("prove") => prove(&args[1..]),
        Some("verify") => verify(&args[1..]),
        Some("assemble") => assemble(&args[1..]),
        Some("help" | "--help" | "-h") => {
            print!("{}", HELP);
            0
        }
        Some("--version" | "-V") => {
            println!("outward {}", env!("CARGO_PKG_VERSION"));
            0
        }
        _ => {
            eprint!("{}", HELP);
            3
        }
    }
}

fn main() {
    // expression trees are walked recursively: use a large stack so that long sums are fine
    let handle = std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(run)
        .expect("cannot start the worker thread");
    std::process::exit(handle.join().unwrap_or(3));
}
