//! Statements and certificates as text: the interface shared with the Python replay.
//!
//! A [`Statement`] is what a human writes: variable names, a box with dyadic endpoints, and
//! conditions in the [`expr`] language. A [`Certificate`] is a statement together
//! with the proof strings found by the prover. Its JSON form is the file that
//! `python/replay.py` re-checks in exact rational arithmetic:
//!
//! ```json
//! {"vars": ["x", "y"],
//!  "box": [["-2", "2"], ["-2", "2"]],
//!  "conds": ["x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100 > 0"],
//!  "tree": "01LL0L...",
//!  "leaf_tests": "0110..."}
//! ```
//!
//! Every entry of `conds` must hold at every point of the box. An entry is a string, or a list
//! of strings of which at least one holds at each point (alternatives).

use crate::bnb::{self, Options, Outcome, Problem, Proof};
use crate::expr;
use crate::interval::Interval;

/// A statement "these conditions hold at every point of this box", kept both as text and in
/// parsed form.
#[derive(Clone, Debug)]
pub struct Statement {
    vars: Vec<String>,
    bounds: Vec<(String, String)>,
    conds: Vec<Vec<String>>,
    problem: Problem,
    root: Vec<Interval>,
}

impl Statement {
    /// Parses a statement.
    ///
    /// * `vars`: distinct ASCII identifiers, at most 36.
    /// * `bounds`: one `(lo, hi)` pair per variable; endpoints are dyadic rationals written as
    ///   in [`expr::parse_dyadic`], for example `"-2"`, `"0.375"` or `"3/8"`.
    /// * `conds`: every group must hold on the box; a group lists alternatives, of which at
    ///   least one must hold at each point. A condition is a relation `a < b`, `a <= b`,
    ///   `a > b`, `a >= b`, or an expression `e` meaning `e < 0`.
    ///
    /// ```
    /// use outward::certificate::Statement;
    /// // on the box, either x < 1/2 or y^2 < x
    /// let s = Statement::new(
    ///     &["x", "y"],
    ///     &[("-1", "1"), ("-1/2", "1/2")],
    ///     &[&["x < 1/2", "y^2 < x"]],
    /// );
    /// assert!(s.is_ok());
    /// ```
    pub fn new(
        vars: &[&str],
        bounds: &[(&str, &str)],
        conds: &[&[&str]],
    ) -> Result<Statement, String> {
        Statement::from_parts(
            vars.iter().map(|s| s.to_string()).collect(),
            bounds
                .iter()
                .map(|(a, b)| (a.to_string(), b.to_string()))
                .collect(),
            conds
                .iter()
                .map(|g| g.iter().map(|s| s.to_string()).collect())
                .collect(),
        )
    }

    /// Like [`Statement::new`], from owned strings.
    pub fn from_parts(
        vars: Vec<String>,
        bounds: Vec<(String, String)>,
        conds: Vec<Vec<String>>,
    ) -> Result<Statement, String> {
        expr::check_vars(&vars)?;
        let root = bounds
            .iter()
            .map(|(lo, hi)| {
                Ok(Interval::new(
                    expr::parse_dyadic(lo)?,
                    expr::parse_dyadic(hi)?,
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        if conds.is_empty() {
            return Err("no conditions".into());
        }
        let groups = conds
            .iter()
            .map(|g| g.iter().map(|s| expr::parse_cond(s, &vars)).collect())
            .collect::<Result<Vec<Vec<_>>, String>>()?;
        let problem = Problem::new(vars.len(), groups)?;
        bnb::check_box(vars.len(), &root)?;
        Ok(Statement {
            vars,
            bounds,
            conds,
            problem,
            root,
        })
    }

    /// The variable names.
    pub fn vars(&self) -> &[String] {
        &self.vars
    }

    /// The box endpoints as written.
    pub fn bounds(&self) -> &[(String, String)] {
        &self.bounds
    }

    /// The conditions as written: groups of alternatives.
    pub fn conds(&self) -> &[Vec<String>] {
        &self.conds
    }

    /// The parsed problem.
    pub fn problem(&self) -> &Problem {
        &self.problem
    }

    /// The box as intervals with exact endpoints.
    pub fn root(&self) -> &[Interval] {
        &self.root
    }

    /// Searches for a proof; see [`bnb::prove`].
    pub fn prove(&self, options: &Options) -> Result<Outcome, String> {
        bnb::prove(&self.problem, &self.root, options)
    }

    /// Re-checks proof strings against this statement in outward-rounded double intervals and
    /// returns the number of leaves; see [`bnb::replay`].
    pub fn verify(&self, tree: &str, leaf_tests: Option<&str>) -> Result<usize, String> {
        bnb::replay(&self.problem, &self.root, tree, leaf_tests)
    }

    /// Packages a proof of this statement as a certificate.
    pub fn certificate(&self, proof: &Proof) -> Certificate {
        Certificate {
            vars: self.vars.clone(),
            bounds: self.bounds.clone(),
            conds: self.conds.clone(),
            tree: proof.tree.clone(),
            leaf_tests: proof.leaf_tests.clone(),
        }
    }
}

/// A statement together with a branch-and-bound proof of it.
///
/// A certificate is plain data. Nothing is known about it until it has been checked, by
/// [`Certificate::verify`] or, independently, by `python/replay.py`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    /// The variable names.
    pub vars: Vec<String>,
    /// The box: one `(lo, hi)` pair of dyadic endpoints per variable.
    pub bounds: Vec<(String, String)>,
    /// The conditions: groups of alternatives.
    pub conds: Vec<Vec<String>>,
    /// The split tree in preorder (see [`bnb`]).
    pub tree: String,
    /// The test digits per leaf and group; `None` when all digits are 0.
    pub leaf_tests: Option<String>,
}

impl Certificate {
    /// Parses the statement and re-checks the proof in outward-rounded double intervals.
    /// Returns the number of leaves.
    pub fn verify(&self) -> Result<usize, String> {
        let s = Statement::from_parts(self.vars.clone(), self.bounds.clone(), self.conds.clone())?;
        s.verify(&self.tree, self.leaf_tests.as_deref())
    }

    /// The number of leaves of the split tree.
    pub fn leaves(&self) -> usize {
        self.tree.bytes().filter(|c| *c == b'L').count()
    }

    /// The certificate as one line of JSON, in the format read by `python/replay.py` and by
    /// `outward verify`. A group with a single alternative is written as a string, a group
    /// with several as a list of strings.
    pub fn to_json(&self) -> String {
        let list = |items: Vec<String>| format!("[{}]", items.join(", "));
        let vars = list(self.vars.iter().map(|v| json_string(v)).collect());
        let bounds = list(
            self.bounds
                .iter()
                .map(|(a, b)| list(vec![json_string(a), json_string(b)]))
                .collect(),
        );
        let conds = list(
            self.conds
                .iter()
                .map(|g| match g.as_slice() {
                    [one] => json_string(one),
                    many => list(many.iter().map(|c| json_string(c)).collect()),
                })
                .collect(),
        );
        let mut out = format!(
            "{{\"vars\": {}, \"box\": {}, \"conds\": {}, \"tree\": {}",
            vars,
            bounds,
            conds,
            json_string(&self.tree)
        );
        if let Some(t) = &self.leaf_tests {
            out.push_str(&format!(", \"leaf_tests\": {}", json_string(t)));
        }
        out.push('}');
        out
    }
}

/// A JSON string literal.
fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statement_round_trip() {
        let s = Statement::new(
            &["x", "y"],
            &[("-1", "1"), ("-1/2", "1/2")],
            &[&["x < 1/2", "y^2 < x"], &["x*y < 1"]],
        )
        .unwrap();
        let Outcome::Proven(proof) = s.prove(&Options::default()).unwrap() else {
            panic!("not proven")
        };
        let c = s.certificate(&proof);
        assert_eq!(c.verify(), Ok(proof.leaves));
        assert_eq!(c.leaves(), proof.leaves);
        let json = c.to_json();
        assert!(json.starts_with(
            "{\"vars\": [\"x\", \"y\"], \"box\": [[\"-1\", \"1\"], [\"-1/2\", \"1/2\"]], \
             \"conds\": [[\"x < 1/2\", \"y^2 < x\"], \"x*y < 1\"], \"tree\": \""
        ));
        // a certificate for a stronger statement must not verify
        let mut bad = c.clone();
        bad.conds[1][0] = "x*y < 1/4".into();
        assert!(bad.verify().is_err());
        let mut bad = c.clone();
        bad.bounds[0].1 = "2".into();
        assert!(bad.verify().is_err());
    }

    #[test]
    fn malformed_statements_are_errors() {
        let b = [("0", "1")];
        assert!(Statement::new(&["x"], &b, &[]).is_err());
        assert!(Statement::new(&["x"], &b, &[&[]]).is_err());
        assert!(Statement::new(&["x"], &[("0", "0.1")], &[&["x < 2"]]).is_err());
        assert!(Statement::new(&["x"], &[("1", "0")], &[&["x < 2"]]).is_err());
        assert!(Statement::new(&["x", "x"], &[("0", "1"), ("0", "1")], &[&["x < 2"]]).is_err());
        assert!(Statement::new(&["x"], &b, &[&["y < 2"]]).is_err());
        assert!(Statement::new(&["x"], &[], &[&["x < 2"]]).is_err());
        assert!(Statement::new(&["x"], &b, &[&["x < 2"]]).is_ok());
    }

    #[test]
    fn json_strings_are_escaped() {
        assert_eq!(
            json_string("a\"b\\c\n\t\u{1}"),
            "\"a\\\"b\\\\c\\n\\t\\u0001\""
        );
    }
}
