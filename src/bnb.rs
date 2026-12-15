//! An interval branch-and-bound prover for inequalities on a box, with replayable certificates.
//!
//! # The statement
//!
//! A [`Problem`] is a conjunction of *groups*; each group is a disjunction of *clauses* `e < 0`
//! or `e <= 0`, where `e` is an expression of the [`expr`](crate::expr) language. The claim is:
//!
//! > at every point of the box, every group has at least one true clause.
//!
//! A single polynomial inequality is one group with one clause. Groups with several clauses
//! express regions: "outside the region, or the inequality holds".
//!
//! # The proof
//!
//! A proof is a binary tree of bisections of the box. On every leaf box, for every group, one
//! clause is proven on the whole leaf by one of two tests:
//!
//! * **Test 0, natural extension.** The interval evaluation of `e` on the leaf is negative.
//! * **Test 1, mean value form with monotonicity.** Let `G_i` enclose `de/dx_i` on the leaf
//!   (symbolic derivative, [`expr::diff`](crate::expr::diff)). A coordinate with `G_i > 0` is fixed
//!   at its upper endpoint and one with `G_i < 0` at its lower endpoint, because the supremum of
//!   `e` is attained there; the gradient is re-enclosed on the smaller face until nothing
//!   changes. Then, with `c` = (fixed endpoints, midpoints of the other coordinates),
//!   `e(c) + sum_i G_i * (X_i - c_i) < 0`.
//!
//! The second test is first-order accurate where the first one suffers from the dependency
//! problem, and typically reduces the number of leaves by one to three orders of magnitude.
//!
//! # The certificate
//!
//! The proof is recorded as two strings ([`Proof`]):
//!
//! * `tree`: the split tree in preorder. `L` is a leaf; a base-36 digit (`0`-`9`, `a`-`z`) means
//!   "bisect the variable with this index at its midpoint", followed by the left and the right
//!   subtree. Hence at most 36 variables.
//! * `leaf_tests` (optional): for every leaf in order, one base-36 digit per group,
//!   `2 * (index of the proven clause) + (test number)`. It is omitted when every digit is 0.
//!
//! Boxes must have dyadic endpoints and the prover only splits at exactly representable
//! midpoints, so the boxes are the same sets here and in the exact rational replay
//! (`python/replay.py`). **The replay is the proof; this module is the search.** The search is
//! rigorous as well (outward-rounded intervals), and its enclosures contain the exact ones, so
//! every certificate the prover writes is accepted by the replay.
//!
//! Most users will want the string-level interface in [`certificate`](crate::certificate).

use crate::expr::{diff, eval, eval_f64, Cond, Expr};
use crate::interval::Interval;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// Largest number of variables (split digits are base 36).
pub const MAX_VARS: usize = 36;
/// Largest number of alternative clauses in one group (`leaf_tests` digits are base 36).
pub const MAX_CLAUSES: usize = 18;

/// One clause `e < 0` or `e <= 0`, with its symbolic gradient.
#[derive(Clone, Debug)]
pub struct Clause {
    /// The expression compared with zero.
    pub e: Expr,
    /// True for `e < 0`, false for `e <= 0`.
    pub strict: bool,
    /// The partial derivatives of `e` with respect to each variable
    /// ([`expr::diff`](crate::expr::diff)).
    pub grad: Vec<Expr>,
}

impl Clause {
    /// Builds a clause from a parsed condition over `nvars` variables.
    pub fn new(cond: Cond, nvars: usize) -> Clause {
        Clause {
            grad: (0..nvars).map(|i| diff(&cond.e, i)).collect(),
            e: cond.e,
            strict: cond.strict,
        }
    }
}

/// A statement to prove: every group has a true clause at every point of a box.
#[derive(Clone, Debug)]
pub struct Problem {
    /// Number of variables.
    pub nvars: usize,
    /// The groups (conjunction) of alternative clauses (disjunction).
    pub groups: Vec<Vec<Clause>>,
}

impl Problem {
    /// Builds a problem from groups of alternative conditions.
    ///
    /// Fails if there are more than [`MAX_VARS`] variables, or if a group is empty or has more
    /// than [`MAX_CLAUSES`] alternatives.
    pub fn new(nvars: usize, groups: Vec<Vec<Cond>>) -> Result<Problem, String> {
        if nvars > MAX_VARS {
            return Err(format!(
                "at most {} variables (split digits are base 36)",
                MAX_VARS
            ));
        }
        if groups.iter().any(|g| g.is_empty() || g.len() > MAX_CLAUSES) {
            return Err(format!(
                "every condition needs 1..{} alternatives",
                MAX_CLAUSES
            ));
        }
        Ok(Problem {
            nvars,
            groups: groups
                .into_iter()
                .map(|g| g.into_iter().map(|c| Clause::new(c, nvars)).collect())
                .collect(),
        })
    }

    /// The problem "every expression of `conds` is `< 0` on the box".
    pub fn all_negative(nvars: usize, conds: &[Expr]) -> Result<Problem, String> {
        Problem::new(
            nvars,
            conds
                .iter()
                .map(|e| {
                    vec![Cond {
                        e: e.clone(),
                        strict: true,
                    }]
                })
                .collect(),
        )
    }
}

/// The rule that chooses which variable to bisect.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Split {
    /// The variable whose interval is widest relative to the root box.
    Width,
    /// The variable with the largest `|de/dx_i| * width_i` for the clause closest to being
    /// proven (the "smear" rule); falls back to [`Split::Width`] when no gradient is available.
    Smear,
}

/// Search options. They affect how a proof is found and how large it is, never whether a
/// certificate is valid.
#[derive(Clone, Debug)]
pub struct Options {
    /// Give up after this many leaves.
    pub max_leaves: usize,
    /// Give up when a box at this depth cannot be decided.
    pub max_depth: usize,
    /// Use the mean value test (test 1) when the natural test fails.
    pub mean_value: bool,
    /// The splitting rule.
    pub split: Split,
    /// Number of threads. The certificate does not depend on it.
    pub threads: usize,
}

impl Default for Options {
    /// The recommended settings: mean value test, smear splitting, one thread, at most two
    /// million leaves and depth 60.
    fn default() -> Options {
        Options {
            mean_value: true,
            split: Split::Smear,
            ..Options::natural()
        }
    }
}

impl Options {
    /// Natural interval extension only, with width splitting.
    ///
    /// Proofs found this way are usually much larger, but every leaf is checked by plain
    /// interval evaluation, the simplest possible argument.
    pub fn natural() -> Options {
        Options {
            max_leaves: 2_000_000,
            max_depth: 60,
            mean_value: false,
            split: Split::Width,
            threads: 1,
        }
    }
}

/// A proof found by [`prove`]: the certificate strings and some statistics.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Proof {
    /// The split tree in preorder (see the [module documentation](self)).
    pub tree: String,
    /// The test digits per leaf and group; `None` when all digits are 0.
    pub leaf_tests: Option<String>,
    /// Number of leaves.
    pub leaves: usize,
    /// Number of leaves on which some group needed the mean value test.
    pub mean_value_leaves: usize,
    /// Depth of the deepest leaf.
    pub max_depth: usize,
}

/// The result of a proof search.
#[derive(Clone, Debug)]
pub enum Outcome {
    /// The statement holds on the whole box; here is the proof.
    Proven(Proof),
    /// The statement is false: at this point of the box every clause of one group is false.
    /// This is established rigorously, by interval evaluation at the point.
    Counterexample(Vec<f64>),
    /// Neither proven nor refuted within the limits of [`Options`].
    GaveUp {
        /// Number of leaves proven before giving up.
        leaves: usize,
        /// A box that could not be decided (empty if unknown).
        worst: Vec<Interval>,
    },
}

#[inline]
fn negative(v: Interval, strict: bool) -> bool {
    if strict {
        v.hi < 0.0
    } else {
        v.hi <= 0.0
    }
}
/// The clause is rigorously false at a point enclosure.
#[inline]
fn refuted(v: Interval, strict: bool) -> bool {
    if strict {
        v.lo >= 0.0
    } else {
        v.lo > 0.0
    }
}

/// Test 1, the mean value form with monotonicity.
///
/// Returns (enclosure of the mean value form, gradient enclosures used, expansion point `c`), or
/// `None` if the test is not applicable.
///
/// First, `e` itself must be defined on the whole box (no divisor interval contains zero): then
/// `e` is a smooth rational function there, which the mean value theorem needs. The symbolic
/// gradient alone would not notice a division inside a subexpression whose derivative
/// simplifies away, such as `(1/x)^0`.
///
/// Then, in rounds: enclose the gradient on the current face for the coordinates that still have
/// positive width; every coordinate whose derivative is strictly positive (negative) there is
/// fixed at its upper (lower) endpoint, since the supremum over the face is attained on that
/// sub-face; repeat while this fixes something. Finally expand around the point `c` = (fixed
/// endpoints, midpoints of the others).
#[allow(clippy::type_complexity)]
fn mean_value(
    cl: &Clause,
    b: &[Interval],
) -> Option<(Interval, Vec<Option<Interval>>, Vec<Interval>)> {
    if eval(&cl.e, b).is_nai() {
        return None;
    }
    let n = b.len();
    let mut face: Vec<Interval> = b.to_vec();
    let mut g: Vec<Option<Interval>> = vec![None; n];
    loop {
        let mut changed = false;
        for i in 0..n {
            g[i] = if face[i].lo < face[i].hi {
                Some(eval(&cl.grad[i], &face))
            } else {
                None
            };
        }
        for i in 0..n {
            if let Some(gi) = g[i] {
                if gi.is_nai() {
                    return None;
                }
                if gi.lo > 0.0 {
                    face[i] = Interval::point(face[i].hi);
                    changed = true;
                } else if gi.hi < 0.0 {
                    face[i] = Interval::point(face[i].lo);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut c = face.clone();
    for i in 0..n {
        if g[i].is_some() {
            c[i] = Interval::point(face[i].mid_exact()?);
        }
    }
    let mut s = eval(&cl.e, &c);
    for i in 0..n {
        if let Some(gi) = g[i] {
            s = s + gi * (face[i] - c[i]);
        }
    }
    if s.is_nai() {
        None
    } else {
        Some((s, g, c))
    }
}
/// Checks one clause on a box with the given test (0: natural extension, 1: mean value form).
///
/// Returns true only if the clause is proven on the whole box. This is the function that
/// `check_clause` of `python/replay.py` mirrors in exact arithmetic.
pub fn check_clause(cl: &Clause, b: &[Interval], test: u32) -> bool {
    match test {
        0 => negative(eval(&cl.e, b), cl.strict),
        1 => mean_value(cl, b).is_some_and(|(s, _, _)| negative(s, cl.strict)),
        _ => false,
    }
}
fn digit(k: usize) -> char {
    std::char::from_digit(k as u32, 36).unwrap()
}

struct Shared<'a> {
    p: &'a Problem,
    o: &'a Options,
    root: &'a [Interval],
    leaves: AtomicUsize,
    stop: AtomicBool,
}
#[derive(Default)]
struct Part {
    digits: String,
    fm: Vec<f64>,
    pending: usize,
    tree: String,
    tests: String,
    leaves: usize,
    mean_value_leaves: usize,
    max_depth: usize,
    cex: Option<Vec<f64>>,
    worst: Option<Vec<Interval>>,
    tasks: Vec<(Vec<Interval>, usize)>,
}

/// What to do with one box: a leaf (its test digits are left in `digits`), the variable to split,
/// stuck, or refuted.
enum Node {
    Leaf(bool),
    Split(usize),
    Stuck,
    Cex(Vec<f64>),
}
fn examine(
    sh: &Shared,
    b: &[Interval],
    depth: usize,
    digits: &mut String,
    fm: &mut Vec<f64>,
) -> Node {
    let (p, o) = (sh.p, sh.o);
    digits.clear();
    let mut used_mv = false;
    // gradient and expansion point of the clause closest to being proven in the first unproven
    // group
    let mut smear: Option<Vec<Option<Interval>>> = None;
    let mut corner: Option<Vec<Interval>> = None;
    let mut all = true;
    for g in &p.groups {
        let mut found = None;
        let mut best: Option<(f64, usize)> = None;
        for (j, cl) in g.iter().enumerate() {
            let v = eval(&cl.e, b);
            if negative(v, cl.strict) {
                found = Some(2 * j);
                break;
            }
            if !v.is_nai() && best.is_none_or(|(h, _)| v.hi < h) {
                best = Some((v.hi, j));
            }
        }
        if found.is_none() && (o.mean_value || o.split == Split::Smear) {
            let mut grads: Vec<(usize, Vec<Option<Interval>>, Vec<Interval>)> = vec![];
            for (j, cl) in g.iter().enumerate() {
                match mean_value(cl, b) {
                    Some((s, _, _)) if o.mean_value && negative(s, cl.strict) => {
                        found = Some(2 * j + 1);
                        used_mv = true;
                        break;
                    }
                    Some((_, gr, c)) => grads.push((j, gr, c)),
                    None => {}
                }
            }
            if found.is_none() {
                let j = best.map_or(0, |(_, j)| j);
                if let Some((_, g, c)) = grads.into_iter().find(|(k, _, _)| *k == j) {
                    smear = Some(g);
                    corner = Some(c);
                }
            }
        }
        match found {
            Some(d) => digits.push(digit(d)),
            None => {
                all = false;
                break;
            }
        }
    }
    if all {
        return Node::Leaf(used_mv);
    }
    // Counterexample test at the midpoint, and at the expansion point of the mean-value test (the
    // corner where a monotone expression is largest): some group with every clause false there. A
    // plain float evaluation is only a filter; the decision is made in interval arithmetic at that
    // point, so a reported counterexample is rigorous.
    fm.clear();
    fm.extend(b.iter().map(|x| x.mid()));
    let suspect = |x: &[f64]| {
        p.groups.iter().any(|g| {
            g.iter()
                .all(|cl| eval_f64(&cl.e, x).partial_cmp(&0.0) != Some(std::cmp::Ordering::Less))
        })
    };
    let refute = |x: &[f64]| {
        let pt: Vec<Interval> = x.iter().map(|v| Interval::point(*v)).collect();
        x.iter().all(|v| v.is_finite())
            && p.groups
                .iter()
                .any(|g| g.iter().all(|cl| refuted(eval(&cl.e, &pt), cl.strict)))
    };
    if suspect(fm) && refute(fm) {
        return Node::Cex(fm.clone());
    }
    if let Some(c) = corner {
        let c: Vec<f64> = c.iter().map(|x| x.lo).collect();
        if suspect(&c) && refute(&c) {
            return Node::Cex(c);
        }
    }
    if depth >= o.max_depth {
        return Node::Stuck;
    }
    // candidates for splitting: positive width and exactly representable midpoint
    let rel = |i: usize| {
        let w = sh.root[i].width();
        if w > 0.0 {
            b[i].width() / w
        } else {
            0.0
        }
    };
    // ties go to the last variable
    let by_width = || {
        let mut k = None;
        #[allow(clippy::needless_range_loop)] // i indexes the box, the root box and the scores
        for i in 0..b.len() {
            if b[i].mid_exact().is_some() && k.is_none_or(|k| rel(i) >= rel(k)) {
                k = Some(i);
            }
        }
        k
    };
    let k = match (&smear, o.split) {
        (Some(g), Split::Smear) => {
            // g: final gradient enclosure of the mean-value test (None for coordinates fixed by
            // monotonicity)
            let score = |i: usize| g[i].map_or(0.0, |gi| gi.mag() * b[i].width());
            let mut k = None;
            let mut ok = true;
            #[allow(clippy::needless_range_loop)]
            for i in 0..b.len() {
                if b[i].mid_exact().is_none() {
                    continue;
                }
                let s = score(i);
                if !s.is_finite() {
                    ok = false;
                    break;
                }
                if k.is_none_or(|k| s > score(k)) {
                    k = Some(i);
                }
            }
            // every third level split by width so that no direction is starved when gradient bounds
            // are poor
            match k {
                Some(k) if ok && score(k) > 0.0 && depth % 3 != 2 => Some(k),
                _ => by_width(),
            }
        }
        _ => by_width(),
    };
    match k {
        Some(k) => Node::Split(k),
        None => Node::Stuck,
    }
}
/// depth-first search below box b; boxes at depth `frontier` (if nonzero) are deferred as tasks
/// (marker '?' in the tree)
fn rec(sh: &Shared, b: Vec<Interval>, depth: usize, frontier: usize, out: &mut Part) -> bool {
    if sh.stop.load(Ordering::Relaxed) {
        return false;
    }
    if frontier > 0 && depth == frontier {
        out.tree.push('?');
        out.tasks.push((b, depth));
        return true;
    }
    let node = {
        let (mut d, mut fm) = (std::mem::take(&mut out.digits), std::mem::take(&mut out.fm));
        let n = examine(sh, &b, depth, &mut d, &mut fm);
        out.digits = d;
        out.fm = fm;
        n
    };
    match node {
        Node::Leaf(mv) => {
            out.tree.push('L');
            out.tests.push_str(&out.digits);
            out.leaves += 1;
            if mv {
                out.mean_value_leaves += 1;
            }
            if depth > out.max_depth {
                out.max_depth = depth;
            }
            // the shared counter is updated in batches (threads would otherwise fight over its
            // cache line)
            out.pending += 1;
            if out.pending >= 256 || sh.o.max_leaves < 4096 {
                let total = sh.leaves.fetch_add(out.pending, Ordering::Relaxed) + out.pending;
                out.pending = 0;
                if total > sh.o.max_leaves {
                    out.worst = Some(b);
                    sh.stop.store(true, Ordering::Relaxed);
                    return false;
                }
            }
            true
        }
        Node::Cex(m) => {
            out.cex = Some(m);
            sh.stop.store(true, Ordering::Relaxed);
            false
        }
        Node::Stuck => {
            out.worst = Some(b);
            sh.stop.store(true, Ordering::Relaxed);
            false
        }
        Node::Split(k) => {
            let mid = b[k].mid_exact().unwrap();
            let mut l = b.clone();
            l[k] = Interval::new(b[k].lo, mid);
            let mut r = b;
            r[k] = Interval::new(mid, r[k].hi);
            out.tree.push(digit(k));
            rec(sh, l, depth + 1, frontier, out) && rec(sh, r, depth + 1, frontier, out)
        }
    }
}
/// Checks that `bx` is a box for `nvars` variables: the right number of non-empty, bounded
/// intervals. Zero-width intervals are allowed.
pub fn check_box(nvars: usize, bx: &[Interval]) -> Result<(), String> {
    if bx.len() != nvars {
        return Err(format!(
            "box has {} intervals for {} variables",
            bx.len(),
            nvars
        ));
    }
    for (i, x) in bx.iter().enumerate() {
        if !(x.lo.is_finite() && x.hi.is_finite() && x.lo <= x.hi) {
            return Err(format!(
                "box interval {} is empty or unbounded: [{}, {}]",
                i, x.lo, x.hi
            ));
        }
    }
    Ok(())
}
/// Searches for a proof of the problem on the box.
///
/// The search is deterministic: the certificate does not depend on the number of threads. With
/// more than one thread the top of the tree is explored sequentially down to a frontier and the
/// subtrees below it in parallel, each on a thread with a large stack.
///
/// Returns an error only for malformed input (see [`check_box`]). Expression trees are walked
/// recursively; for very large expressions call this from a thread with a large stack, as the
/// command-line tool does.
///
/// ```
/// use outward::bnb::{prove, replay, Options, Outcome, Problem};
/// use outward::{expr, Interval};
/// let vars = ["x".to_string()];
/// let cond = expr::parse_cond("x^4 - x^2 < 1", &vars).unwrap();
/// let problem = Problem::new(1, vec![vec![cond]]).unwrap();
/// let bx = [Interval::new(-1.0, 1.0)];
/// let Outcome::Proven(proof) = prove(&problem, &bx, &Options::default()).unwrap() else {
///     panic!("not proven")
/// };
/// assert_eq!(replay(&problem, &bx, &proof.tree, proof.leaf_tests.as_deref()), Ok(proof.leaves));
/// ```
pub fn prove(p: &Problem, bx: &[Interval], o: &Options) -> Result<Outcome, String> {
    check_box(p.nvars, bx)?;
    let sh = Shared {
        p,
        o,
        root: bx,
        leaves: AtomicUsize::new(0),
        stop: AtomicBool::new(false),
    };
    let threads = o.threads.max(1);
    // top of the tree sequentially down to a frontier, then the frontier subtrees in parallel,
    // stitched in order
    let frontier = if threads == 1 {
        0
    } else {
        (threads.next_power_of_two().trailing_zeros() as usize + 6).min(o.max_depth)
    };
    let mut top = Part::default();
    let ok = rec(&sh, bx.to_vec(), 0, frontier, &mut top);
    let fail = |part: &mut Part, sh: &Shared| -> Outcome {
        if let Some(c) = part.cex.take() {
            Outcome::Counterexample(c)
        } else {
            Outcome::GaveUp {
                leaves: sh.leaves.load(Ordering::Relaxed),
                worst: part.worst.take().unwrap_or_default(),
            }
        }
    };
    if !ok {
        return Ok(fail(&mut top, &sh));
    }
    let tasks = std::mem::take(&mut top.tasks);
    let mut parts: Vec<Option<Part>> = (0..tasks.len()).map(|_| None).collect();
    if !tasks.is_empty() {
        let next = AtomicUsize::new(0);
        let slots = std::sync::Mutex::new(&mut parts);
        let (sh, tasks, next, slots) = (&sh, &tasks, &next, &slots);
        std::thread::scope(|s| {
            for _ in 0..threads {
                std::thread::Builder::new()
                    .stack_size(256 << 20)
                    .spawn_scoped(s, move || loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= tasks.len() || sh.stop.load(Ordering::Relaxed) {
                            break;
                        }
                        let mut part = Part::default();
                        let (b, d) = &tasks[i];
                        rec(sh, b.clone(), *d, 0, &mut part);
                        slots.lock().unwrap()[i] = Some(part);
                    })
                    .expect("spawn");
            }
        });
    }
    // failures: report the first counterexample in tree order, else give up
    if sh.stop.load(Ordering::Relaxed) {
        let mut parts: Vec<Part> = parts.into_iter().flatten().collect();
        if let Some(i) = parts.iter().position(|q| q.cex.is_some()) {
            return Ok(fail(&mut parts[i], &sh));
        }
        let i = parts.iter().position(|q| q.worst.is_some());
        return Ok(match i {
            Some(i) => fail(&mut parts[i], &sh),
            None => Outcome::GaveUp {
                leaves: sh.leaves.load(Ordering::Relaxed),
                worst: vec![],
            },
        });
    }
    let mut pr = Proof {
        leaves: top.leaves,
        mean_value_leaves: top.mean_value_leaves,
        max_depth: top.max_depth,
        ..Default::default()
    };
    let mut tests = String::new();
    if tasks.is_empty() {
        pr.tree = top.tree;
        tests = top.tests;
    } else {
        // the top part's leaves and the tasks interleave in preorder; rebuild both strings in order
        let ng = p.groups.len();
        let mut ti = 0;
        let mut li = 0;
        let mut it = parts.into_iter();
        for ch in top.tree.chars() {
            if ch == '?' {
                let q = it.next().unwrap().expect("task finished");
                pr.tree.push_str(&q.tree);
                tests.push_str(&q.tests);
                pr.leaves += q.leaves;
                pr.mean_value_leaves += q.mean_value_leaves;
                pr.max_depth = pr.max_depth.max(q.max_depth);
                ti += 1;
            } else {
                pr.tree.push(ch);
                if ch == 'L' {
                    tests.push_str(&top.tests[li * ng..(li + 1) * ng]);
                    li += 1;
                }
            }
        }
        debug_assert!(ti == tasks.len());
    }
    pr.leaf_tests = if tests.bytes().all(|c| c == b'0') {
        None
    } else {
        Some(tests)
    };
    Ok(Outcome::Proven(pr))
}
/// Re-checks a certificate in outward-rounded double intervals and returns the number of leaves.
///
/// This is the same algorithm as `replay` in `python/replay.py`. It is rigorous, but it shares
/// the interval code with the prover; the Python replay in exact rational arithmetic is the
/// independent check. An error describes the first thing that is wrong with the certificate.
pub fn replay(
    p: &Problem,
    bx: &[Interval],
    tree: &str,
    leaf_tests: Option<&str>,
) -> Result<usize, String> {
    check_box(p.nvars, bx)?;
    let t = tree.as_bytes();
    let lt = leaf_tests.map(|s| s.as_bytes());
    let ng = p.groups.len();
    let (mut pos, mut leaves) = (0usize, 0usize);
    let mut stack: Vec<Vec<Interval>> = vec![bx.to_vec()];
    while let Some(b) = stack.pop() {
        let c = *t.get(pos).ok_or("tree ends early")?;
        pos += 1;
        if c == b'L' {
            for (gi, g) in p.groups.iter().enumerate() {
                let d = match lt {
                    None => 0,
                    Some(s) => (*s.get(leaves * ng + gi).ok_or("leaf_tests too short")? as char)
                        .to_digit(36)
                        .ok_or("bad leaf_tests digit")? as usize,
                };
                let cl = g
                    .get(d / 2)
                    .ok_or("leaf_tests names a clause that does not exist")?;
                if !check_clause(cl, &b, (d % 2) as u32) {
                    return Err(format!(
                        "leaf {}: condition {} not proven on {:?}",
                        leaves, gi, b
                    ));
                }
            }
            leaves += 1;
        } else {
            if !(c.is_ascii_digit() || c.is_ascii_lowercase()) {
                return Err(format!("bad tree symbol {:?}", c as char));
            }
            let k = (c as char).to_digit(36).unwrap() as usize;
            if k >= b.len() {
                return Err(format!("split of variable {} which does not exist", k));
            }
            let mid = b[k]
                .mid_exact()
                .ok_or("split of a zero-width variable, or a midpoint that is not a double")?;
            let mut l = b.clone();
            l[k] = Interval::new(b[k].lo, mid);
            let mut r = b;
            r[k] = Interval::new(mid, r[k].hi);
            stack.push(r);
            stack.push(l);
        }
    }
    if pos != t.len() {
        return Err("tree has trailing symbols".into());
    }
    if let Some(s) = lt {
        if s.len() != leaves * ng {
            return Err("leaf_tests has the wrong length".into());
        }
    }
    Ok(leaves)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::{eval_f64, parse, parse_cond};
    use crate::testutil::Rng;
    fn vars(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }
    fn problem(vs: &[&str], conds: &[&[&str]]) -> Problem {
        let names = vars(vs);
        Problem::new(
            names.len(),
            conds
                .iter()
                .map(|g| g.iter().map(|s| parse_cond(s, &names).unwrap()).collect())
                .collect(),
        )
        .unwrap()
    }
    fn mvo() -> Options {
        Options {
            mean_value: true,
            split: Split::Smear,
            ..Options::natural()
        }
    }
    #[test]
    fn proves_and_replays() {
        let p = problem(
            &["x", "y"],
            &[&["-(x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 + 1/100)"]],
        );
        let b = [Interval::new(-2.0, 2.0), Interval::new(-2.0, 2.0)];
        let Outcome::Proven(nat) = prove(&p, &b, &Options::natural()).unwrap() else {
            panic!()
        };
        assert_eq!(nat.leaves, 80948);
        assert!(nat.leaf_tests.is_none());
        assert_eq!(replay(&p, &b, &nat.tree, None), Ok(80948));
        let Outcome::Proven(mv) = prove(&p, &b, &mvo()).unwrap() else {
            panic!()
        };
        assert!(mv.leaves < 2000 && mv.mean_value_leaves > 0);
        assert_eq!(
            replay(&p, &b, &mv.tree, mv.leaf_tests.as_deref()),
            Ok(mv.leaves)
        );
        // the mean-value leaves are not provable by the natural test: dropping leaf_tests must fail
        assert!(replay(&p, &b, &mv.tree, None).is_err());
        assert!(
            replay(&p, &b, "L", None).is_err() && replay(&p, &b, &nat.tree[1..], None).is_err()
        );
        assert!(
            replay(&p, &b, &format!("{}L", nat.tree), None).is_err()
                && replay(&p, &b, "2LL", None).is_err()
                && replay(&p, &b, "?", None).is_err()
        );
    }
    #[test]
    fn threads_do_not_change_the_certificate() {
        let p = problem(
            &["x", "y", "z"],
            &[&["-(x^4 + y^4 + z^4 - 3*x*y*z + 1/8*x^2*y^2 + 3/10)"]],
        );
        let b = [Interval::new(-2.0, 2.0); 3];
        let Outcome::Proven(a) = prove(&p, &b, &mvo()).unwrap() else {
            panic!()
        };
        for t in [2, 3, 8] {
            let Outcome::Proven(c) = prove(
                &p,
                &b,
                &Options {
                    threads: t,
                    ..mvo()
                },
            )
            .unwrap() else {
                panic!()
            };
            assert!(
                a.tree == c.tree
                    && a.leaf_tests == c.leaf_tests
                    && a.leaves == c.leaves
                    && a.mean_value_leaves == c.mean_value_leaves
            );
        }
        // failures are reported with threads too
        let q = problem(&["x", "y", "z"], &[&["x*y*z - 7"]]);
        for t in [1, 4] {
            assert!(matches!(
                prove(
                    &q,
                    &b,
                    &Options {
                        threads: t,
                        ..mvo()
                    }
                )
                .unwrap(),
                Outcome::Counterexample(_)
            ));
        }
        assert!(matches!(
            prove(
                &p,
                &b,
                &Options {
                    threads: 4,
                    max_leaves: 50,
                    ..mvo()
                }
            )
            .unwrap(),
            Outcome::GaveUp { .. }
        ));
    }
    #[test]
    fn counterexamples_are_rigorous() {
        // x^2 - 2 < 0 is false at x = 2 (corner), true at the midpoint 0: the prover must find a
        // point where it fails
        let p = problem(&["x"], &[&["x^2 - 2"]]);
        match prove(&p, &[Interval::new(-2.0, 2.0)], &Options::natural()).unwrap() {
            Outcome::Counterexample(c) => assert!(c[0] * c[0] - 2.0 >= 0.0),
            _ => panic!("expected a counterexample"),
        }
        // with the mean-value machinery the corner where the expression is largest is tested too
        let p = problem(&["x", "y", "z"], &[&["x*y*z - 7"]]);
        assert!(matches!(
            prove(&p, &[Interval::new(-2.0, 2.0); 3], &mvo()).unwrap(),
            Outcome::Counterexample(_)
        ));
        // pre-release bug: the old float midpoint test reported a "counterexample" for a true
        // statement: (1e30 - x) - 1e30 = -x < 0 on [1, 2], but in doubles it evaluates to 0 at
        // every point
        let names = vars(&["x"]);
        let e = parse("(1e30 - x) - 1e30", &names).unwrap();
        assert!(
            eval_f64(&e, &[1.5]) >= 0.0,
            "the float evaluation is wrong here, which is the point of the test"
        );
        let p = Problem::all_negative(1, &[e]).unwrap();
        assert!(matches!(
            prove(
                &p,
                &[Interval::new(1.0, 2.0)],
                &Options {
                    max_leaves: 1000,
                    ..Options::natural()
                }
            )
            .unwrap(),
            Outcome::GaveUp { .. }
        ));
    }
    #[test]
    fn deep_bisection_keeps_exact_midpoints() {
        // pre-release bug: 1 - x > 0 fails only at x = 1; the old prover bisected past the
        // precision of a double (rounded midpoints, boxes that differ from the exact replay). Now
        // it stops with GaveUp when no exact midpoint is left.
        let p = problem(&["x"], &[&["x^2 - 1"]]);
        let r = prove(
            &p,
            &[Interval::new(0.0, 1.0)],
            &Options {
                max_depth: 200,
                max_leaves: 100000,
                ..Options::natural()
            },
        )
        .unwrap();
        assert!(matches!(
            r,
            Outcome::GaveUp { .. } | Outcome::Counterexample(_)
        ));
    }
    #[test]
    fn degenerate_and_empty_boxes() {
        let p = problem(&["x", "y"], &[&["x*y - 1"]]);
        // pre-release bug: a zero-width coordinate used to panic (0/0 in the split rule)
        let Outcome::Proven(pr) = prove(
            &p,
            &[Interval::new(-1.0, 1.0), Interval::point(0.5)],
            &Options::natural(),
        )
        .unwrap() else {
            panic!()
        };
        assert!(!pr.tree.contains('1'));
        assert!(prove(
            &p,
            &[Interval::new(1.0, -1.0), Interval::point(0.5)],
            &Options::natural()
        )
        .is_err());
        assert!(prove(&p, &[Interval::new(-1.0, 1.0)], &Options::natural()).is_err());
        assert!(prove(
            &p,
            &[Interval::new(-1.0, f64::INFINITY), Interval::point(0.5)],
            &Options::natural()
        )
        .is_err());
        assert!(
            replay(
                &p,
                &[Interval::new(-1.0, 1.0), Interval::point(0.5)],
                "1LL",
                None
            )
            .is_err(),
            "split of a zero-width variable"
        );
    }
    #[test]
    fn alternatives_and_non_strict() {
        let p = problem(&["x", "y"], &[&["x < 1/2", "y^2 - x < 0"]]);
        let b = [Interval::new(-1.0, 1.0), Interval::new(-0.5, 0.5)];
        let Outcome::Proven(pr) = prove(&p, &b, &Options::natural()).unwrap() else {
            panic!()
        };
        let lt = pr
            .leaf_tests
            .clone()
            .expect("second alternative must be used somewhere");
        assert!(lt.contains('2') && lt.contains('0'));
        assert_eq!(replay(&p, &b, &pr.tree, Some(&lt)), Ok(pr.leaves));
        assert!(replay(&p, &b, &pr.tree, None).is_err());
        // eps * (x^2 - 2) <= 0 on eps >= 0: one leaf, thanks to exact zeros; the strict version is
        // false at eps = 0
        let q = problem(&["x", "eps"], &[&["eps*(x^2 - 2) <= 0"]]);
        let be = [Interval::new(-1.0, 1.0), Interval::new(0.0, 1.0)];
        let Outcome::Proven(pr) = prove(&q, &be, &Options::natural()).unwrap() else {
            panic!()
        };
        assert_eq!(pr.tree, "L");
        let q = problem(&["x", "eps"], &[&["eps*(x^2 - 2) < 0"]]);
        assert!(!matches!(
            prove(
                &q,
                &be,
                &Options {
                    max_leaves: 500,
                    ..Options::natural()
                }
            )
            .unwrap(),
            Outcome::Proven(_)
        ));
    }
    /// soundness of the two tests against sampling: whenever a test accepts a box, the expression
    /// is negative at every sampled point of the box
    #[test]
    fn tests_are_sound_on_random_expressions() {
        let names = vars(&["x", "y", "z"]);
        let mut r = Rng::new(2026);
        let mut accepted = [0usize; 2];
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
        ];
        for _ in 0..400 {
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
            let s = format!("{} - {}", s, r.below(4));
            let cl = {
                let c = parse_cond(&s, &names).unwrap();
                Clause {
                    grad: (0..3).map(|i| diff(&c.e, i)).collect(),
                    e: c.e,
                    strict: true,
                }
            };
            for _ in 0..6 {
                let b: Vec<Interval> = (0..3)
                    .map(|_| {
                        let lo = (r.below(17) as f64 - 8.0) / 4.0;
                        Interval::new(lo, lo + [0.0, 0.125, 0.5, 1.0][r.below(4)])
                    })
                    .collect();
                for test in 0..2u32 {
                    if !check_clause(&cl, &b, test) {
                        continue;
                    }
                    accepted[test as usize] += 1;
                    for _ in 0..40 {
                        let x: Vec<f64> = b
                            .iter()
                            .map(|i| {
                                if r.below(3) == 0 {
                                    if r.below(2) == 0 {
                                        i.lo
                                    } else {
                                        i.hi
                                    }
                                } else {
                                    r.uniform(i.lo, i.hi)
                                }
                            })
                            .collect();
                        let v = eval_f64(&cl.e, &x);
                        assert!(
                            v < 1e-9,
                            "{} accepted by test {} on {:?} but = {} at {:?}",
                            s,
                            test,
                            b,
                            v,
                            x
                        );
                    }
                }
            }
        }
        assert!(
            accepted[0] > 100 && accepted[1] > 100,
            "tests should accept some boxes: {:?}",
            accepted
        );
    }
}
