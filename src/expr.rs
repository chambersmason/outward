//! A small expression language for polynomial and rational inequalities.
//!
//! The same language is implemented twice: here, for the prover, and in `python/replay.py`, for
//! the exact replay of certificates. The two parsers must build the same tree for every input
//! and reject the same inputs; `tests/agreement.rs` checks this on a fixture of a few hundred
//! cases, including the derivative trees.
//!
//! # Grammar
//!
//! ```text
//! cond     := sum [ ("<" | "<=" | ">" | ">=") sum ]     conditions only, see parse_cond
//! sum      := prod (("+" | "-") prod)*                   left-associative
//! prod     := unary (("*" | "/") unary)*                 left-associative
//! unary    := "-" unary | power
//! power    := atom [ "^" INT ]                           INT: digits only, at most 1000
//! atom     := "(" sum ")" | variable | number
//! number   := (digits ["." digits*] | "." digits) [("e" | "E") ["+" | "-"] digits]
//! variable := [A-Za-z_][A-Za-z0-9_]*                     ASCII only, must be declared
//! ```
//!
//! So `-x^2` is `-(x^2)`, `a/b*c` is `(a/b)*c`, `x^2^3` is an error, and there is no implicit
//! multiplication and no unary plus. Whitespace is space, tab, CR and LF; any other character is
//! an error. Nesting (parentheses and unary minus) is limited to 100 levels and decimal exponents
//! to 400 in absolute value.
//!
//! # Numbers are exact
//!
//! A literal such as `0.1` means the real number 1/10. Since that is not a double, the parser
//! stores a one-ulp-wide [`Interval`] that contains it ([`literal`]); `1/3` is the division of
//! two exact integers and is enclosed by interval division. The Python replay uses the exact
//! rational value.
//!
//! ```
//! use outward::expr::{parse, eval};
//! use outward::Interval;
//! let vars = ["x".to_string(), "y".to_string()];
//! let e = parse("x^2 - 2*x*y + 0.1", &vars).unwrap();
//! let range = eval(&e, &[Interval::new(0.0, 1.0), Interval::new(-1.0, 1.0)]);
//! assert!(range.lo <= -1.9 && range.hi >= 3.1);   // encloses the true range [-0.9, 3.1]
//! ```

use crate::interval::Interval;
/// Largest exponent accepted after `^`.
pub const MAX_POW: u32 = 1000;
/// Largest absolute value of the decimal exponent of a literal.
pub const MAX_EXP10: u32 = 400;
/// Largest nesting depth of parentheses and unary minus signs.
pub const MAX_NEST: usize = 100;

/// An expression tree.
///
/// Built by [`parse`] and by [`diff`]. Variables are referred to by their index in the list of
/// variable names given to the parser.
#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    /// A decimal literal: an enclosure of its exact value (a point when the value is a double)
    /// and its source text.
    Num(Interval, String),
    /// A small integer produced by differentiation (never by the parser).
    Int(u32),
    /// The variable with this index.
    Var(usize),
    /// Sum.
    Add(Box<Expr>, Box<Expr>),
    /// Difference.
    Sub(Box<Expr>, Box<Expr>),
    /// Product.
    Mul(Box<Expr>, Box<Expr>),
    /// Quotient. Undefined (poison) where the divisor interval contains zero.
    Div(Box<Expr>, Box<Expr>),
    /// Negation.
    Neg(Box<Expr>),
    /// Power with a non-negative integer exponent.
    Pow(Box<Expr>, u32),
}

/// A condition in normal form: `e < 0` (strict) or `e <= 0`.
#[derive(Clone, Debug, PartialEq)]
pub struct Cond {
    /// The expression compared with zero.
    pub e: Expr,
    /// True for `e < 0`, false for `e <= 0`.
    pub strict: bool,
}

/// True if `s` is an ASCII identifier `[A-Za-z_][A-Za-z0-9_]*`.
pub fn is_ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && (b[0].is_ascii_alphabetic() || b[0] == b'_')
        && b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
}

/// Checks that the variable names are distinct ASCII identifiers.
pub fn check_vars(vars: &[String]) -> Result<(), String> {
    for (i, v) in vars.iter().enumerate() {
        if !is_ident(v) {
            return Err(format!("variable name {:?} is not an ASCII identifier", v));
        }
        if vars[..i].contains(v) {
            return Err(format!("duplicate variable name {:?}", v));
        }
    }
    Ok(())
}
#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Num(String),
    Id(String),
    Op(&'static str),
}
fn tokenize(s: &str) -> Result<Vec<Tok>, String> {
    let c = s.as_bytes();
    let mut out = vec![];
    let mut i = 0;
    let dig = |i: usize| i < c.len() && c[i].is_ascii_digit();
    while i < c.len() {
        let ch = c[i];
        if ch == b' ' || ch == b'\t' || ch == b'\r' || ch == b'\n' {
            i += 1;
            continue;
        }
        if ch.is_ascii_digit() || (ch == b'.' && dig(i + 1)) {
            let st = i;
            if ch == b'.' {
                i += 1;
                while dig(i) {
                    i += 1;
                }
            } else {
                while dig(i) {
                    i += 1;
                }
                if i < c.len() && c[i] == b'.' {
                    i += 1;
                    while dig(i) {
                        i += 1;
                    }
                }
            }
            // exponent only if complete: e [+-] digits
            if i < c.len() && (c[i] == b'e' || c[i] == b'E') {
                let mut j = i + 1;
                if j < c.len() && (c[j] == b'+' || c[j] == b'-') {
                    j += 1;
                }
                if dig(j) {
                    while dig(j) {
                        j += 1;
                    }
                    i = j;
                }
            }
            out.push(Tok::Num(s[st..i].to_string()));
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == b'_' {
            let st = i;
            while i < c.len() && (c[i].is_ascii_alphanumeric() || c[i] == b'_') {
                i += 1;
            }
            out.push(Tok::Id(s[st..i].to_string()));
            continue;
        }
        let two = if i + 1 < c.len() {
            &c[i..i + 2]
        } else {
            &c[i..i + 1]
        };
        let op = match (ch, two) {
            (_, b"<=") => "<=",
            (_, b">=") => ">=",
            (b'<', _) => "<",
            (b'>', _) => ">",
            (b'+', _) => "+",
            (b'-', _) => "-",
            (b'*', _) => "*",
            (b'/', _) => "/",
            (b'^', _) => "^",
            (b'(', _) => "(",
            (b')', _) => ")",
            _ => {
                return Err(format!(
                    "unexpected character {:?} at byte {}",
                    s[i..].chars().next().unwrap(),
                    i
                ))
            }
        };
        out.push(Tok::Op(op));
        i += op.len();
    }
    Ok(out)
}
struct P<'a> {
    t: &'a [Tok],
    p: usize,
    vars: &'a [String],
    nest: usize,
}
impl<'a> P<'a> {
    fn peek_op(&self) -> Option<&'static str> {
        match self.t.get(self.p) {
            Some(Tok::Op(o)) => Some(*o),
            _ => None,
        }
    }
    fn sum(&mut self) -> Result<Expr, String> {
        let mut a = self.prod()?;
        while let Some(op) = self.peek_op() {
            if op != "+" && op != "-" {
                break;
            }
            self.p += 1;
            let b = self.prod()?;
            a = if op == "+" {
                Expr::Add(Box::new(a), Box::new(b))
            } else {
                Expr::Sub(Box::new(a), Box::new(b))
            };
        }
        Ok(a)
    }
    fn prod(&mut self) -> Result<Expr, String> {
        let mut a = self.unary()?;
        while let Some(op) = self.peek_op() {
            if op != "*" && op != "/" {
                break;
            }
            self.p += 1;
            let b = self.unary()?;
            a = if op == "*" {
                Expr::Mul(Box::new(a), Box::new(b))
            } else {
                Expr::Div(Box::new(a), Box::new(b))
            };
        }
        Ok(a)
    }
    fn unary(&mut self) -> Result<Expr, String> {
        if self.peek_op() == Some("-") {
            self.p += 1;
            self.nest += 1;
            if self.nest > MAX_NEST {
                return Err("expression nested too deeply".into());
            }
            let e = self.unary()?;
            self.nest -= 1;
            return Ok(Expr::Neg(Box::new(e)));
        }
        self.power()
    }
    fn power(&mut self) -> Result<Expr, String> {
        let a = self.atom()?;
        if self.peek_op() == Some("^") {
            self.p += 1;
            let n = match self.t.get(self.p) {
                Some(Tok::Num(s)) if s.bytes().all(|c| c.is_ascii_digit()) && s.len() <= 6 => {
                    s.parse::<u32>().unwrap()
                }
                _ => {
                    return Err(
                        "the exponent after ^ must be a non-negative integer literal".into(),
                    )
                }
            };
            if n > MAX_POW {
                return Err(format!("exponent {} exceeds {}", n, MAX_POW));
            }
            self.p += 1;
            if self.peek_op() == Some("^") {
                return Err("chained ^ is not allowed; use parentheses".into());
            }
            return Ok(Expr::Pow(Box::new(a), n));
        }
        Ok(a)
    }
    fn atom(&mut self) -> Result<Expr, String> {
        let tok = self
            .t
            .get(self.p)
            .cloned()
            .ok_or("unexpected end of expression")?;
        self.p += 1;
        match tok {
            Tok::Op("(") => {
                self.nest += 1;
                if self.nest > MAX_NEST {
                    return Err("expression nested too deeply".into());
                }
                let e = self.sum()?;
                self.nest -= 1;
                if self.peek_op() != Some(")") {
                    return Err("missing )".into());
                }
                self.p += 1;
                Ok(e)
            }
            Tok::Op(o) => Err(format!("unexpected {:?}", o)),
            Tok::Id(s) => self
                .vars
                .iter()
                .position(|x| *x == s)
                .map(Expr::Var)
                .ok_or(format!("unknown identifier {:?}", s)),
            Tok::Num(s) => Ok(Expr::Num(literal(&s)?, s)),
        }
    }
}

/// A rigorous enclosure of an unsigned decimal literal such as `0.1`, `3` or `2.5e-3`.
///
/// The result is a point if the decimal value is exactly a double, and otherwise the interval
/// between the two neighbours of the correctly rounded value (Rust's `f64` parser rounds
/// correctly, so the exact value lies strictly between them).
///
/// ```
/// use outward::expr::literal;
/// assert_eq!(literal("0.375").unwrap().width(), 0.0);
/// let tenth = literal("0.1").unwrap();
/// assert!(tenth.lo < 0.1 && 0.1 < tenth.hi);
/// assert!(literal("-1").is_err() && literal("inf").is_err());
/// ```
pub fn literal(s: &str) -> Result<Interval, String> {
    if !matches!(tokenize(s).as_deref(), Ok([Tok::Num(t)]) if t == s) {
        return Err(format!("bad number {:?}", s));
    }
    if let Some(i) = s.find(['e', 'E']) {
        let ex = s[i + 1..]
            .trim_start_matches(['+', '-'])
            .trim_start_matches('0');
        if ex.len() > 3 || ex.parse::<u32>().unwrap_or(0) > MAX_EXP10 {
            return Err(format!("exponent of literal {} exceeds {}", s, MAX_EXP10));
        }
    }
    let v: f64 = s.parse().map_err(|_| format!("bad number {:?}", s))?;
    if decimal_is_exact(s, v) {
        Ok(Interval::point(v))
    } else {
        Ok(Interval::new(v.next_down(), v.next_up()))
    }
}

/// Is the decimal string `s` (digits, optional point, optional exponent; no sign) exactly equal
/// to the double `v`? Conservative: returns false when the check does not fit in 128-bit
/// integers.
fn decimal_is_exact(s: &str, v: f64) -> bool {
    if !v.is_finite() {
        return false;
    }
    let (mant, exp) = match s.find(['e', 'E']) {
        Some(i) => (
            &s[..i],
            match s[i + 1..].parse::<i32>() {
                Ok(e) => e,
                Err(_) => return false,
            },
        ),
        None => (s, 0),
    };
    let (ip, fp) = match mant.find('.') {
        Some(i) => (&mant[..i], &mant[i + 1..]),
        None => (mant, ""),
    };
    let digits: String = format!("{}{}", ip, fp);
    let digits = digits.trim_start_matches('0');
    let mut e10 = exp - fp.len() as i32;
    let digits = {
        let t = digits.trim_end_matches('0');
        e10 += (digits.len() - t.len()) as i32;
        t
    };
    if digits.is_empty() {
        return v == 0.0;
    }
    if digits.len() > 36 {
        return false;
    }
    let m: u128 = match digits.parse() {
        Ok(m) => m,
        Err(_) => return false,
    };
    ratio_equals(m, e10, v)
}
/// m * 10^e10 == v exactly? (v finite, m > 0)
fn ratio_equals(m: u128, e10: i32, v: f64) -> bool {
    if v <= 0.0 {
        return false;
    }
    // v = f * 2^e2 with f an odd-or-any integer < 2^53
    let bits = v.to_bits();
    let be = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let (mut f, mut e2) = if be == 0 {
        (frac as u128, -1074)
    } else {
        ((frac | (1u64 << 52)) as u128, be - 1075)
    };
    while f % 2 == 0 {
        f /= 2;
        e2 += 1;
    }
    // compare m * 10^e10 with f * 2^e2: move everything to integers  m * 5^a * 2^b == f * 5^c * 2^d
    let (mut lhs, mut rhs) = (m, f);
    let (mut l2, mut r2) = (0i32, 0i32);
    if e10 >= 0 {
        for _ in 0..e10 {
            lhs = match lhs.checked_mul(5) {
                Some(x) => x,
                None => return false,
            };
        }
        l2 += e10;
    } else {
        for _ in 0..(-e10) {
            rhs = match rhs.checked_mul(5) {
                Some(x) => x,
                None => return false,
            };
        }
        r2 += -e10;
    }
    if e2 >= 0 {
        r2 += e2;
    } else {
        l2 += -e2;
    }
    // strip common powers of two, then both shifts must fit
    let c = l2.min(r2);
    l2 -= c;
    r2 -= c;
    while l2 > 0 && rhs % 2 == 0 {
        rhs /= 2;
        l2 -= 1;
    }
    while r2 > 0 && lhs % 2 == 0 {
        lhs /= 2;
        r2 -= 1;
    }
    if l2 > 0 {
        if l2 > 120 {
            return false;
        }
        lhs = match lhs.checked_mul(1u128 << l2) {
            Some(x) => x,
            None => return false,
        };
    }
    if r2 > 0 {
        if r2 > 120 {
            return false;
        }
        rhs = match rhs.checked_mul(1u128 << r2) {
            Some(x) => x,
            None => return false,
        };
    }
    lhs == rhs
}

/// The exact value of a box endpoint: `"-3"`, `"0.375"`, `"5/8"`, `"-1/1024"`, `"2.5e-1"`.
///
/// Box endpoints must be dyadic rationals that are exactly doubles, so that the box is the same
/// set of real numbers in the prover and in the exact replay. Anything else (`"0.1"`, `"1/3"`)
/// is an error rather than being rounded.
///
/// ```
/// use outward::expr::parse_dyadic;
/// assert_eq!(parse_dyadic("-3/8"), Ok(-0.375));
/// assert!(parse_dyadic("0.1").is_err());
/// ```
pub fn parse_dyadic(s: &str) -> Result<f64, String> {
    let err = || {
        format!("box endpoint {:?} is not a dyadic rational that is exactly a double (use e.g. \"-2\", \"0.375\", \"3/8\")", s)
    };
    let (neg, body) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s),
    };
    let is_num = |t: &str| {
        !t.is_empty()
            && tokenize(t)
                .map(|v| v.len() == 1 && matches!(v[0], Tok::Num(_)))
                .unwrap_or(false)
            && !t.contains(|c: char| c.is_whitespace())
    };
    let v = if let Some((p, q)) = body.split_once('/') {
        if !(p.bytes().all(|c| c.is_ascii_digit()) && q.bytes().all(|c| c.is_ascii_digit()))
            || p.is_empty()
            || q.is_empty()
            || p.len() > 18
            || q.len() > 18
        {
            return Err(err());
        }
        let (pi, qi): (u128, u128) = (p.parse().unwrap(), q.parse().unwrap());
        if qi == 0 {
            return Err(err());
        }
        if pi == 0 {
            0.0
        } else {
            // in lowest terms the denominator must be a power of two and the numerator must fit in
            // 53 bits
            let g = {
                let (mut a, mut b) = (pi, qi);
                while b != 0 {
                    let t = a % b;
                    a = b;
                    b = t;
                }
                a
            };
            let (pn, qn) = (pi / g, qi / g);
            if !qn.is_power_of_two() || pn >= (1u128 << 53) {
                return Err(err());
            }
            pn as f64 / qn as f64
        }
    } else {
        if !is_num(body) {
            return Err(err());
        }
        literal(body).map_err(|_| err())?; // exponent limits
        let v: f64 = body.parse().map_err(|_| err())?;
        if !decimal_is_exact(body, v) {
            return Err(err());
        }
        v
    };
    if !v.is_finite() {
        return Err(err());
    }
    Ok(if neg { -v } else { v })
}

/// Parses an expression over the given variables (see the [module documentation](self) for the
/// grammar). Relations are not allowed here; use [`parse_cond`] for conditions.
pub fn parse(src: &str, vars: &[String]) -> Result<Expr, String> {
    let toks = tokenize(src)?;
    parse_tokens(&toks, vars).map_err(|e| format!("{} in {:?}", e, src))
}
fn parse_tokens(toks: &[Tok], vars: &[String]) -> Result<Expr, String> {
    if toks.iter().any(|t| {
        matches!(
            t,
            Tok::Op("<") | Tok::Op("<=") | Tok::Op(">") | Tok::Op(">=")
        )
    }) {
        return Err("a relation is only allowed at the top level of a condition".into());
    }
    let mut p = P {
        t: toks,
        p: 0,
        vars,
        nest: 0,
    };
    let e = p.sum()?;
    if p.p != toks.len() {
        return Err(format!(
            "unexpected token {:?} (no implicit multiplication)",
            toks[p.p]
        ));
    }
    Ok(e)
}

/// Parses a condition and brings it to the normal form `e < 0` or `e <= 0`.
///
/// An expression `e` alone means `e < 0`. `a < b` becomes `a - b < 0` and `a > b` becomes
/// `b - a < 0`; `<=` and `>=` give the non-strict versions. When the right-hand side is the
/// single token `0`, the expression is `a` (or `-a`) itself.
pub fn parse_cond(src: &str, vars: &[String]) -> Result<Cond, String> {
    let toks = tokenize(src)?;
    let rels: Vec<usize> = toks
        .iter()
        .enumerate()
        .filter(|(_, t)| {
            matches!(
                t,
                Tok::Op("<") | Tok::Op("<=") | Tok::Op(">") | Tok::Op(">=")
            )
        })
        .map(|(i, _)| i)
        .collect();
    let w = |e: String| format!("{} in {:?}", e, src);
    if rels.is_empty() {
        return Ok(Cond {
            e: parse_tokens(&toks, vars).map_err(w)?,
            strict: true,
        });
    }
    if rels.len() > 1 {
        return Err(w("more than one relation".into()));
    }
    let k = rels[0];
    let op = match &toks[k] {
        Tok::Op(o) => *o,
        _ => unreachable!(),
    };
    let lhs = parse_tokens(&toks[..k], vars).map_err(w)?;
    let rhs_t = &toks[k + 1..];
    let rhs = parse_tokens(rhs_t, vars).map_err(w)?;
    let zero = rhs_t.len() == 1 && rhs_t[0] == Tok::Num("0".into());
    let less = op == "<" || op == "<=";
    let e = match (less, zero) {
        (true, true) => lhs,
        (true, false) => Expr::Sub(Box::new(lhs), Box::new(rhs)),
        (false, true) => Expr::Neg(Box::new(lhs)),
        (false, false) => Expr::Sub(Box::new(rhs), Box::new(lhs)),
    };
    Ok(Cond {
        e,
        strict: op == "<" || op == ">",
    })
}

/// The canonical text of a tree, identical to `sexpr` in `python/replay.py`: variables as `x0`,
/// `x1`, ...; literals as written; integers made by differentiation as `#k`.
///
/// This is how the test suite compares the trees built by the two parsers.
pub fn sexpr(e: &Expr) -> String {
    match e {
        Expr::Num(_, s) => s.clone(),
        Expr::Int(k) => format!("#{}", k),
        Expr::Var(i) => format!("x{}", i),
        Expr::Add(a, b) => format!("(+ {} {})", sexpr(a), sexpr(b)),
        Expr::Sub(a, b) => format!("(- {} {})", sexpr(a), sexpr(b)),
        Expr::Mul(a, b) => format!("(* {} {})", sexpr(a), sexpr(b)),
        Expr::Div(a, b) => format!("(/ {} {})", sexpr(a), sexpr(b)),
        Expr::Neg(a) => format!("(neg {})", sexpr(a)),
        Expr::Pow(a, n) => format!("(^ {} {})", sexpr(a), n),
    }
}
fn is_int(e: &Expr, k: u32) -> bool {
    matches!(e, Expr::Int(j) if *j == k)
}
fn add(a: Expr, b: Expr) -> Expr {
    if is_int(&a, 0) {
        b
    } else if is_int(&b, 0) {
        a
    } else {
        Expr::Add(Box::new(a), Box::new(b))
    }
}
fn sub(a: Expr, b: Expr) -> Expr {
    if is_int(&b, 0) {
        a
    } else if is_int(&a, 0) {
        neg(b)
    } else {
        Expr::Sub(Box::new(a), Box::new(b))
    }
}
fn mul(a: Expr, b: Expr) -> Expr {
    if is_int(&a, 0) || is_int(&b, 0) {
        Expr::Int(0)
    } else if is_int(&a, 1) {
        b
    } else if is_int(&b, 1) {
        a
    } else {
        Expr::Mul(Box::new(a), Box::new(b))
    }
}
fn div(a: Expr, b: Expr) -> Expr {
    if is_int(&a, 0) {
        Expr::Int(0)
    } else {
        Expr::Div(Box::new(a), Box::new(b))
    }
}
fn neg(a: Expr) -> Expr {
    if is_int(&a, 0) {
        Expr::Int(0)
    } else {
        Expr::Neg(Box::new(a))
    }
}
fn pow(a: Expr, n: u32) -> Expr {
    if n == 1 {
        a
    } else {
        Expr::Pow(Box::new(a), n)
    }
}

/// The symbolic partial derivative of `e` with respect to variable `i`.
///
/// The rules, and the simplifications (of the integers `#0` and `#1` only), are the same as in
/// `diff` of `python/replay.py`, so that the prover and the replay evaluate the same derivative
/// tree:
///
/// ```text
/// d(c) = #0     d(x_i) = #1     d(x_j) = #0     d(-a) = -(da)     d(a ± b) = da ± db
/// d(a * b) = da * b + a * db
/// d(a / b) = (da * b - a * db) / b^2          (da / b when db = #0)
/// d(a^n)   = (#n * a^(n-1)) * da              (#0 for n = 0, da for n = 1; a^1 is written a)
/// ```
pub fn diff(e: &Expr, i: usize) -> Expr {
    match e {
        Expr::Num(..) | Expr::Int(_) => Expr::Int(0),
        Expr::Var(j) => Expr::Int(if *j == i { 1 } else { 0 }),
        Expr::Neg(a) => neg(diff(a, i)),
        Expr::Add(a, b) => add(diff(a, i), diff(b, i)),
        Expr::Sub(a, b) => sub(diff(a, i), diff(b, i)),
        Expr::Mul(a, b) => add(
            mul(diff(a, i), (**b).clone()),
            mul((**a).clone(), diff(b, i)),
        ),
        Expr::Div(a, b) => {
            let (da, db) = (diff(a, i), diff(b, i));
            if is_int(&db, 0) {
                div(da, (**b).clone())
            } else {
                div(
                    sub(mul(da, (**b).clone()), mul((**a).clone(), db)),
                    Expr::Pow(b.clone(), 2),
                )
            }
        }
        Expr::Pow(a, n) => {
            if *n == 0 {
                return Expr::Int(0);
            }
            let da = diff(a, i);
            if *n == 1 || is_int(&da, 0) {
                return da;
            }
            mul(mul(Expr::Int(*n), pow((**a).clone(), *n - 1)), da)
        }
    }
}

/// Evaluates `e` on the box `x` in outward-rounded interval arithmetic.
///
/// The result contains `e(p)` for every point `p` of the box at which `e` is defined. It is
/// poison ([`Interval::is_nai`]) when a divisor interval contains zero.
///
/// # Panics
///
/// Panics if `e` refers to a variable index that is not in `x`.
pub fn eval(e: &Expr, x: &[Interval]) -> Interval {
    match e {
        Expr::Num(v, _) => *v,
        Expr::Int(k) => Interval::point(*k as f64),
        Expr::Var(i) => x[*i],
        Expr::Add(a, b) => eval(a, x) + eval(b, x),
        Expr::Sub(a, b) => eval(a, x) - eval(b, x),
        Expr::Mul(a, b) => eval(a, x) * eval(b, x),
        Expr::Div(a, b) => eval(a, x) / eval(b, x),
        Expr::Neg(a) => -eval(a, x),
        Expr::Pow(a, n) => eval(a, x).powi(*n),
    }
}

/// Evaluates `e` at a point in plain double arithmetic. Not rigorous; meant for searches, plots
/// and tests. Literals are taken at the midpoint of their enclosure.
///
/// # Panics
///
/// Panics if `e` refers to a variable index that is not in `x`.
pub fn eval_f64(e: &Expr, x: &[f64]) -> f64 {
    match e {
        Expr::Num(v, _) => 0.5 * v.lo + 0.5 * v.hi,
        Expr::Int(k) => *k as f64,
        Expr::Var(i) => x[*i],
        Expr::Add(a, b) => eval_f64(a, x) + eval_f64(b, x),
        Expr::Sub(a, b) => eval_f64(a, x) - eval_f64(b, x),
        Expr::Mul(a, b) => eval_f64(a, x) * eval_f64(b, x),
        Expr::Div(a, b) => eval_f64(a, x) / eval_f64(b, x),
        Expr::Neg(a) => -eval_f64(a, x),
        Expr::Pow(a, n) => eval_f64(a, x).powi(*n as i32),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn v() -> Vec<String> {
        vec!["x".to_string(), "y".to_string()]
    }
    #[test]
    fn precedence_and_trees() {
        let s = |t: &str| sexpr(&parse(t, &v()).unwrap());
        assert_eq!(s("-x^2"), "(neg (^ x0 2))");
        assert_eq!(s("x-y-x"), "(- (- x0 x1) x0)");
        assert_eq!(s("x/y*x"), "(* (/ x0 x1) x0)");
        assert_eq!(s("2*x^2*y - 3/4"), "(- (* (* 2 (^ x0 2)) x1) (/ 3 4))");
        assert_eq!(s("x*-y"), "(* x0 (neg x1))");
    }
    #[test]
    fn rejects_garbage() {
        // regressions: the Python tokenizer used to skip unknown characters silently and Rust
        // accepted non-ASCII letters
        for t in [
            "", "x+", "2x", "x y", "x^2^3", "x^-1", "x^y", "+x", "x#", "x.", "αx", "1e", "x**2",
            "x^1001", "1e401", "x<0", "(x", "x)", "٣",
        ] {
            assert!(parse(t, &v()).is_err(), "{:?} should be rejected", t);
        }
        assert!(
            check_vars(&["x".into(), "x".into()]).is_err()
                && check_vars(&["2x".into()]).is_err()
                && check_vars(&["é".into()]).is_err()
                && check_vars(&v()).is_ok()
        );
    }
    #[test]
    fn literals_are_enclosed_and_exact_when_possible() {
        for (t, exact) in [
            ("0.5", true),
            ("0.375", true),
            ("1e2", true),
            ("100", true),
            ("2.5e-1", true),
            ("9007199254740992", true),
            ("0", true),
            ("0.0", true),
            ("1e22", true),
            ("0.1", false),
            ("1e-3", false),
            ("9007199254740993", false),
            ("0.30000000000000004", false),
            ("1e23", false),
            ("123456789012345678901234567890", false),
            ("1e-400", false),
        ] {
            let iv = literal(t).unwrap();
            assert_eq!(iv.lo == iv.hi, exact, "literal {}", t);
            let f: f64 = t.parse().unwrap();
            assert!(iv.contains(f));
        }
        // 0.1 is strictly inside its enclosure: 0.1 > the double below 0.1000000000000000055...
        let iv = literal("0.1").unwrap();
        assert!(iv.lo < 0.1 && 0.1 < iv.hi);
        // pre-release bug: a 16-digit integer above 2^53 used to be widened but "9007199254740993"
        // style 16+ digit handling relied on length only
        assert!(
            literal("1e400").unwrap().hi == f64::INFINITY
                && literal("1e400").unwrap().lo == f64::MAX
        );
    }
    #[test]
    fn dyadic_endpoints() {
        for (t, x) in [
            ("-2", -2.0),
            ("0.375", 0.375),
            ("3/8", 0.375),
            ("-1/1024", -1.0 / 1024.0),
            ("2.5e-1", 0.25),
            ("6/16", 0.375),
            ("0", 0.0),
            ("1e3", 1000.0),
        ] {
            assert_eq!(parse_dyadic(t), Ok(x), "{}", t);
        }
        // pre-release bug: "0.1" and "1/3" were silently rounded to the nearest double (a different
        // box than the exact replay uses)
        for t in [
            "0.1",
            "1/3",
            "1e-3",
            "",
            "x",
            "1/0",
            "+2",
            "1 / 2",
            "--1",
            "1/2/2",
            "0x10",
            "inf",
            "nan",
            "1e999",
            "9007199254740993",
        ] {
            assert!(parse_dyadic(t).is_err(), "{:?}", t);
        }
    }
    #[test]
    fn conditions() {
        let c = |t: &str| {
            let c = parse_cond(t, &v()).unwrap();
            (sexpr(&c.e), c.strict)
        };
        assert_eq!(c("x"), ("x0".into(), true));
        assert_eq!(c("x < 0"), ("x0".into(), true));
        assert_eq!(c("x <= y"), ("(- x0 x1)".into(), false));
        assert_eq!(c("x > 0"), ("(neg x0)".into(), true));
        assert_eq!(c("x >= 1/2"), ("(- (/ 1 2) x0)".into(), false));
        for t in ["x < y < 1", "(x < 1)", "x <", "x = 1"] {
            assert!(parse_cond(t, &v()).is_err());
        }
    }
    #[test]
    fn derivatives_match_finite_differences() {
        for t in [
            "x^3*y - 2*x/y + (x+y)^4",
            "x/(1+x^2*y^2)",
            "-(x-y)^5/(2+y)",
            "(x*y)^2 - x^0 + y^1",
            "1/3*x - 0.1*y*x",
        ] {
            let e = parse(t, &v()).unwrap();
            let p = [0.7, 1.3];
            let h = 1e-6;
            for i in 0..2 {
                let d = eval_f64(&diff(&e, i), &p);
                let mut a = p;
                let mut b = p;
                a[i] += h;
                b[i] -= h;
                let fd = (eval_f64(&e, &a) - eval_f64(&e, &b)) / (2.0 * h);
                assert!(
                    (d - fd).abs() < 1e-6 * (1.0 + fd.abs()),
                    "{} d/dx{}: {} vs {}",
                    t,
                    i,
                    d,
                    fd
                );
            }
        }
        let s = |t: &str, i: usize| sexpr(&diff(&parse(t, &v()).unwrap(), i));
        assert_eq!(
            s("x^2", 0),
            "(* (* #2 x0) #1)".replace("(* (* #2 x0) #1)", "(* #2 x0)")
        );
        assert_eq!(s("x^2", 1), "#0");
        assert_eq!(s("x*y", 0), "x1");
        assert_eq!(s("3*x + y", 0), "3");
        assert_eq!(s("x/y", 0), "(/ #1 x1)");
        assert_eq!(s("x/y", 1), "(/ (neg x0) (^ x1 2))");
        assert_eq!(s("x^3", 0), "(* #3 (^ x0 2))");
    }
    #[test]
    fn interval_evaluation_encloses_points() {
        let e = parse("x^3*y - 2*x/(y+3) + (x-y)^4 - 0.1", &v()).unwrap();
        let b = [Interval::new(-1.0, 0.5), Interval::new(-0.25, 2.0)];
        let iv = eval(&e, &b);
        for i in 0..=20 {
            for j in 0..=20 {
                let p = [
                    b[0].lo + 1.5 * i as f64 / 20.0,
                    b[1].lo + 2.25 * j as f64 / 20.0,
                ];
                assert!(iv.contains(eval_f64(&e, &p)));
            }
        }
        assert!(
            eval(&parse("1/x", &v()).unwrap(), &b).is_nai()
                && eval(&parse("0*(1/x)", &v()).unwrap(), &b).is_nai()
        );
    }
}
