#!/usr/bin/env python3
"""Exact replay of outward branch-and-bound certificates.

    python3 replay.py [--fast] certificate.json [more.json ...]

Standard library only. Every decision is made in exact rational arithmetic (fractions.Fraction),
so no rounding is involved and no floating-point behaviour has to be trusted.

The claim checked by replay(cert): at every point of the box cert["box"], every entry of
cert["conds"] holds. An entry is a string (a relation "a < b", "a <= b", "a > b", "a >= b", or an
expression e meaning e < 0) or a list of such strings, of which at least one holds at each point.

The proof: cert["tree"] is a binary tree of bisections in preorder: "L" is a leaf, a base-36 digit
k means "bisect variable k at its midpoint". On each leaf, one alternative of every entry is
proven on the whole leaf, either by interval evaluation (test 0) or by the mean value form with
monotonicity (test 1). The optional cert["leaf_tests"] has one base-36 digit per leaf and entry:
2 * (index of the alternative) + test; without it every digit is 0. The leaves cover the box, so
the claim holds on the box. docs/SOUNDNESS.md gives the argument in full.

Grammar of expressions (the same as src/expr.rs):
    sum := prod (("+"|"-") prod)*      prod := unary (("*"|"/") unary)*
    unary := "-" unary | power         power := atom ["^" INT]
    atom := "(" sum ")" | variable | number
Decimal literals are exact rationals ("0.1" is 1/10).

With --fast (or replay(cert, fast=True)) each leaf is first tried in outward-rounded double
arithmetic and re-checked exactly only if that does not prove it. This is rigorous as well, but it
additionally trusts IEEE 754 double arithmetic; the default trusts integer arithmetic only.
"""
import re
import sys
from fractions import Fraction as Fr

MAX_POW, MAX_EXP10, MAX_NEST = 1000, 400, 100
_TOKEN = re.compile(r"(?P<num>(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?)|(?P<id>[A-Za-z_][A-Za-z0-9_]*)|(?P<op><=|>=|[-+*/^()<>])")
_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_RELS = ("<", "<=", ">", ">=")

class Undefined(ValueError):
    """division by an interval containing 0"""

def _tokens(s):
    out = []; i = 0
    while i < len(s):
        if s[i] in " \t\r\n": i += 1; continue
        m = _TOKEN.match(s, i)
        if not m: raise ValueError("unexpected character %r at %d" % (s[i], i))
        out.append((m.lastgroup, m.group())); i = m.end()
    return out

def _number(t):
    """exact value of a decimal literal"""
    mant, _, ex = t.replace("E", "e").partition("e")
    ex = int(ex) if ex else 0
    if abs(ex) > MAX_EXP10: raise ValueError("exponent of literal %s exceeds %d" % (t, MAX_EXP10))
    ip, _, fp = mant.partition(".")
    return Fr(int((ip + fp) or "0"), 10 ** len(fp)) * Fr(10) ** ex

def check_vars(names):
    for i, v in enumerate(names):
        if not (isinstance(v, str) and _IDENT.fullmatch(v)): raise ValueError("variable name %r is not an ASCII identifier" % (v,))
        if v in names[:i]: raise ValueError("duplicate variable name %r" % (v,))

def _parse_tokens(toks, names):
    if any(t[1] in _RELS for t in toks): raise ValueError("a relation is only allowed at the top level of a condition")
    pos = [0]; nest = [0]
    def peek(): return toks[pos[0]][1] if pos[0] < len(toks) and toks[pos[0]][0] == "op" else None
    def deeper():
        nest[0] += 1
        if nest[0] > MAX_NEST: raise ValueError("expression nested too deeply")
    def ssum():
        a = prod()
        while peek() in ("+", "-"):
            op = peek(); pos[0] += 1; b = prod(); a = (op, a, b)
        return a
    def prod():
        a = unary()
        while peek() in ("*", "/"):
            op = peek(); pos[0] += 1; b = unary(); a = (op, a, b)
        return a
    def unary():
        if peek() == "-":
            pos[0] += 1; deeper(); e = unary(); nest[0] -= 1; return ("neg", e)
        return power()
    def power():
        a = atom()
        if peek() == "^":
            pos[0] += 1
            if pos[0] >= len(toks) or toks[pos[0]][0] != "num" or not re.fullmatch(r"[0-9]{1,6}", toks[pos[0]][1]):
                raise ValueError("the exponent after ^ must be a non-negative integer literal")
            n = int(toks[pos[0]][1])
            if n > MAX_POW: raise ValueError("exponent %d exceeds %d" % (n, MAX_POW))
            pos[0] += 1
            if peek() == "^": raise ValueError("chained ^ is not allowed; use parentheses")
            return ("^", a, n)
        return a
    def atom():
        if pos[0] >= len(toks): raise ValueError("unexpected end of expression")
        kind, t = toks[pos[0]]; pos[0] += 1
        if kind == "op":
            if t != "(": raise ValueError("unexpected %r" % t)
            deeper(); e = ssum(); nest[0] -= 1
            if peek() != ")": raise ValueError("missing )")
            pos[0] += 1; return e
        if kind == "id":
            if t not in names: raise ValueError("unknown identifier %r" % t)
            return ("var", names.index(t))
        return ("num", _number(t), t)
    e = ssum()
    if pos[0] != len(toks): raise ValueError("unexpected token %r (no implicit multiplication)" % (toks[pos[0]][1],))
    return e

def parse(src, names):
    """expression -> tree of tuples: ("num", value, text), ("int", k), ("var", i), ("neg", a), ("^", a, n), (op, a, b)"""
    toks = _tokens(src)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000 + 8 * len(toks)))   # trees are walked recursively
    return _parse_tokens(toks, list(names))

def parse_cond(src, names):
    """condition -> (e, strict) meaning e < 0 (strict) or e <= 0"""
    toks = _tokens(src); names = list(names)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000 + 8 * len(toks)))
    rels = [i for i, t in enumerate(toks) if t[1] in _RELS]
    if not rels: return (_parse_tokens(toks, names), True)
    if len(rels) > 1: raise ValueError("more than one relation")
    k = rels[0]; op = toks[k][1]
    lhs = _parse_tokens(toks[:k], names); rhs_t = toks[k + 1:]; rhs = _parse_tokens(rhs_t, names)
    zero = rhs_t == [("num", "0")]
    if op in ("<", "<="): e = lhs if zero else ("-", lhs, rhs)
    else: e = ("neg", lhs) if zero else ("-", rhs, lhs)
    return (e, op in ("<", ">"))

def sexpr(e):
    """canonical text of a tree (the same as expr::sexpr in Rust)"""
    k = e[0]
    if k == "num": return e[2]
    if k == "int": return "#%d" % e[1]
    if k == "var": return "x%d" % e[1]
    if k == "neg": return "(neg %s)" % sexpr(e[1])
    if k == "^": return "(^ %s %d)" % (sexpr(e[1]), e[2])
    return "(%s %s %s)" % (k, sexpr(e[1]), sexpr(e[2]))

_I0, _I1 = ("int", 0), ("int", 1)
def _add(a, b): return b if a == _I0 else a if b == _I0 else ("+", a, b)
def _neg(a): return _I0 if a == _I0 else ("neg", a)
def _sub(a, b): return a if b == _I0 else _neg(b) if a == _I0 else ("-", a, b)
def _mul(a, b): return _I0 if a == _I0 or b == _I0 else b if a == _I1 else a if b == _I1 else ("*", a, b)
def _div(a, b): return _I0 if a == _I0 else ("/", a, b)

def diff(e, i):
    """symbolic partial derivative with respect to variable i (same rules and simplifications as expr::diff in Rust)"""
    k = e[0]
    if k == "num" or k == "int": return _I0
    if k == "var": return _I1 if e[1] == i else _I0
    if k == "neg": return _neg(diff(e[1], i))
    if k == "+": return _add(diff(e[1], i), diff(e[2], i))
    if k == "-": return _sub(diff(e[1], i), diff(e[2], i))
    if k == "*": return _add(_mul(diff(e[1], i), e[2]), _mul(e[1], diff(e[2], i)))
    if k == "/":
        da = diff(e[1], i); db = diff(e[2], i)
        if db == _I0: return _div(da, e[2])
        return _div(_sub(_mul(da, e[2]), _mul(e[1], db)), ("^", e[2], 2))
    if k == "^":
        n = e[2]
        if n == 0: return _I0
        da = diff(e[1], i)
        if n == 1 or da == _I0: return da
        return _mul(_mul(("int", n), e[1] if n == 2 else ("^", e[1], n - 1)), da)
    raise ValueError(k)

def ieval(e, box):
    """interval (lo, hi) of expression e on box (list of (lo, hi) Fractions), exact rational arithmetic.
    Raises Undefined if a divisor interval contains 0."""
    k = e[0]
    if k == "var": return box[e[1]]
    if k == "num" or k == "int": return (e[1], e[1])
    if k == "neg": a = ieval(e[1], box); return (-a[1], -a[0])
    if k == "^":
        a = ieval(e[1], box); n = e[2]
        if n == 0: return (Fr(1), Fr(1))
        lo = a[0] ** n; hi = a[1] ** n
        if n % 2 == 1 or a[0] >= 0: return (lo, hi)
        if a[1] <= 0: return (hi, lo)
        return (Fr(0), max(lo, hi))
    a = ieval(e[1], box); b = ieval(e[2], box)
    if k == "+": return (a[0] + b[0], a[1] + b[1])
    if k == "-": return (a[0] - b[1], a[1] - b[0])
    if k == "*":
        a0, a1 = a; b0, b1 = b                     # by signs: two products instead of four in most cases
        if a0 >= 0:
            if b0 >= 0: return (a0 * b0, a1 * b1)
            if b1 <= 0: return (a1 * b0, a0 * b1)
            return (a1 * b0, a1 * b1)
        if a1 <= 0:
            if b0 >= 0: return (a0 * b1, a1 * b0)
            if b1 <= 0: return (a1 * b1, a0 * b0)
            return (a0 * b1, a0 * b0)
        if b0 >= 0: return (a0 * b1, a1 * b1)
        if b1 <= 0: return (a1 * b0, a0 * b0)
        return (min(a0 * b1, a1 * b0), max(a0 * b0, a1 * b1))
    if k == "/":
        if b[0] <= 0 <= b[1]: raise Undefined("division by an interval containing 0")
        q = (a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1]); return (min(q), max(q))
    raise ValueError(k)

def _negative(hi, strict): return hi < 0 if strict else hi <= 0

def mean_value_upper(e, grad, box):
    """Upper bound of e on the box by the mean value theorem with monotonicity (test 1).
    G_i encloses de/dx_i on the current face. Where G_i > 0 the supremum over the face is attained at the upper
    endpoint of x_i, where G_i < 0 at the lower one: fix those coordinates and enclose the gradient again on the
    smaller face, until nothing changes. Then, with c = (fixed endpoints, midpoints of the other coordinates), for x
    in the face  e(x) = e(c) + sum_i de/dx_i(xi) (x_i - c_i)  <=  e(c) + sum_i max(G_i * (X_i - c_i)).
    The first step evaluates e itself on the whole box and raises Undefined if a divisor interval contains 0: this
    guarantees that e is defined and differentiable at every point of the box, which the argument above needs
    (the symbolic gradient alone does not see a division inside a subexpression whose derivative simplifies away)."""
    ieval(e, box)
    n = len(box); face = list(box)
    while True:
        g = [ieval(grad[i], face) if face[i][0] < face[i][1] else None for i in range(n)]
        changed = False
        for i in range(n):
            if g[i] is None: continue
            if g[i][0] > 0: face[i] = (face[i][1], face[i][1]); changed = True
            elif g[i][1] < 0: face[i] = (face[i][0], face[i][0]); changed = True
        if not changed: break
    c = [face[i] if g[i] is None else ((face[i][0] + face[i][1]) / 2,) * 2 for i in range(n)]
    s = ieval(e, c)[1]
    for i in range(n):
        if g[i] is not None:
            r = face[i][1] - c[i][0]                       # the face is [c - r, c + r] in this coordinate
            s += max(g[i][0] * r, g[i][1] * r, -g[i][0] * r, -g[i][1] * r)
    return s

def check_clause(clause, box, test):
    """clause = [e, strict, grad or None]; True if the clause is proven on the whole box by the given test"""
    e, strict = clause[0], clause[1]
    try:
        if test == 0: return _negative(ieval(e, box)[1], strict)
        if test == 1:
            if clause[2] is None: clause[2] = [diff(e, i) for i in range(len(box))]
            return _negative(mean_value_upper(e, clause[2], box), strict)
    except Undefined:
        return False
    raise AssertionError("unknown test %r" % (test,))

# ---- optional float filter: the same tests in outward-rounded double arithmetic (every result widened by one ulp
# on each side, exactly like src/interval.rs). A leaf it cannot prove is re-checked in exact arithmetic, so the filter only
# saves time. Anything unusual (overflow, NaN, an inexact midpoint) raises _Inexact and falls back to exact arithmetic.
import math
_INF = math.inf; _MAX = sys.float_info.max
class _Inexact(Exception): pass
def _float_ok():
    # IEEE double, round to nearest, no double rounding (x87): otherwise the filter is switched off
    return sys.float_info.mant_dig == 53 and sys.float_info.radix == 2 and 1.0 + (2.0 ** -53 + 2.0 ** -64) == 1.0 + 2.0 ** -52 \
        and 0.1 + 0.2 == 0.30000000000000004 and math.nextafter(1.0, _INF) == 1.0 + 2.0 ** -52
def _fwide(lo, hi):
    if not (-_MAX <= lo and hi <= _MAX): raise _Inexact()        # also catches NaN
    return (math.nextafter(lo, -_INF), math.nextafter(hi, _INF))
def _fin(x):
    if not (-_MAX <= x <= _MAX): raise _Inexact()                 # also catches NaN
    return x
# endpoint operations rounded down / up; a zero operand makes the result exact, so it is not widened (as in src/interval.rs)
def _mul_dn(a, b): return 0.0 if a == 0.0 or b == 0.0 else math.nextafter(_fin(a * b), -_INF)
def _mul_up(a, b): return 0.0 if a == 0.0 or b == 0.0 else math.nextafter(_fin(a * b), _INF)
def _add_dn(a, b): return b if a == 0.0 else a if b == 0.0 else math.nextafter(_fin(a + b), -_INF)
def _add_up(a, b): return b if a == 0.0 else a if b == 0.0 else math.nextafter(_fin(a + b), _INF)
def _div_dn(a, b): return 0.0 if a == 0.0 else math.nextafter(_fin(a / b), -_INF)
def _div_up(a, b): return 0.0 if a == 0.0 else math.nextafter(_fin(a / b), _INF)
def _fadd(a, b): return (_add_dn(a[0], b[0]), _add_up(a[1], b[1]))
def _fsub(a, b): return (_add_dn(a[0], -b[1]), _add_up(a[1], -b[0]))
def _fnum(q):
    try: v = q.numerator / q.denominator                          # correctly rounded
    except OverflowError: raise _Inexact()
    return (v, v) if Fr(v) == q else _fwide(v, v)
def _ftree(e):
    """the tree with float enclosures of the literals"""
    k = e[0]
    if k == "num": return ("num", _fnum(e[1]))
    if k == "int": return ("num", (float(e[1]), float(e[1])))
    if k == "var": return e
    if k == "neg": return ("neg", _ftree(e[1]))
    if k == "^": return ("^", _ftree(e[1]), e[2])
    return (k, _ftree(e[1]), _ftree(e[2]))
def _fmul(a, b):
    a0, a1 = a; b0, b1 = b                         # by signs, exactly as Mul in src/interval.rs
    if a0 >= 0.0:
        if b0 >= 0.0: return (_mul_dn(a0, b0), _mul_up(a1, b1))
        if b1 <= 0.0: return (_mul_dn(a1, b0), _mul_up(a0, b1))
        return (_mul_dn(a1, b0), _mul_up(a1, b1))
    if a1 <= 0.0:
        if b0 >= 0.0: return (_mul_dn(a0, b1), _mul_up(a1, b0))
        if b1 <= 0.0: return (_mul_dn(a1, b1), _mul_up(a0, b0))
        return (_mul_dn(a0, b1), _mul_up(a0, b0))
    if b0 >= 0.0: return (_mul_dn(a0, b1), _mul_up(a1, b1))
    if b1 <= 0.0: return (_mul_dn(a1, b0), _mul_up(a0, b0))
    return (min(_mul_dn(a0, b1), _mul_dn(a1, b0)), max(_mul_up(a0, b0), _mul_up(a1, b1)))
def _fpow_pt(x, n):
    r = None; b = (x, x)                           # binary exponentiation, n >= 1, as pow_point in src/interval.rs
    while True:
        if n & 1: r = b if r is None else _fmul(r, b)
        n >>= 1
        if n == 0: return r
        b = _fmul(b, b)
def feval(e, box):
    """outward-rounded float interval of a tree made by _ftree; raises Undefined or _Inexact"""
    k = e[0]
    if k == "var": return box[e[1]]
    if k == "num": return e[1]
    if k == "neg": a = feval(e[1], box); return (-a[1], -a[0])
    if k == "^":
        a = feval(e[1], box); n = e[2]
        if n == 0: return (1.0, 1.0)
        if n == 1: return a
        if a[0] == a[1]:
            r = _fpow_pt(a[0], n); return (max(r[0], 0.0), r[1]) if n % 2 == 0 else r
        pl = _fpow_pt(a[0], n); ph = _fpow_pt(a[1], n)
        if n % 2 == 1: return (pl[0], ph[1])
        if a[0] >= 0: return (max(pl[0], 0.0), ph[1])
        if a[1] <= 0: return (max(ph[0], 0.0), pl[1])
        return (0.0, max(pl[1], ph[1]))
    a = feval(e[1], box); b = feval(e[2], box)
    if k == "+": return _fadd(a, b)
    if k == "-": return _fsub(a, b)
    if k == "*": return _fmul(a, b)
    if k == "/":
        if b[0] <= 0 <= b[1]: raise Undefined("division by an interval containing 0")
        a0, a1 = a; b0, b1 = b
        return (min(_div_dn(a0, b0), _div_dn(a0, b1), _div_dn(a1, b0), _div_dn(a1, b1)),
                max(_div_up(a0, b0), _div_up(a0, b1), _div_up(a1, b0), _div_up(a1, b1)))
    raise ValueError(k)
def _fmid(lo, hi):
    """exact midpoint of two doubles, or _Inexact"""
    a = 0.5 * lo; b = 0.5 * hi
    if (a != 0.0 and abs(a) < sys.float_info.min) or (b != 0.0 and abs(b) < sys.float_info.min): raise _Inexact()
    s = a + b; bb = s - a
    if (a - (s - bb)) + (b - bb) != 0.0 or not (lo < s < hi): raise _Inexact()
    return s
def _fmean_value_upper(e, grad, box):
    """mean_value_upper in outward-rounded doubles (box endpoints must be the exact endpoints)"""
    feval(e, box)                                  # e must be defined on the whole box, as in mean_value_upper
    n = len(box); face = list(box)
    while True:
        g = [feval(grad[i], face) if face[i][0] < face[i][1] else None for i in range(n)]
        changed = False
        for i in range(n):
            if g[i] is None: continue
            if g[i][0] > 0: face[i] = (face[i][1], face[i][1]); changed = True
            elif g[i][1] < 0: face[i] = (face[i][0], face[i][0]); changed = True
        if not changed: break
    c = [face[i] if g[i] is None else (_fmid(face[i][0], face[i][1]),) * 2 for i in range(n)]
    s = feval(e, c)
    for i in range(n):
        if g[i] is not None:
            s = _fadd(s, _fmul(g[i], _fsub(face[i], c[i])))
    return s[1]
def _fcheck(clause, fbox, test):
    """float filter for check_clause: True only if proven; False means "ask the exact test" """
    try:
        if clause[3] is None: clause[3] = _ftree(clause[0])
        if test == 0: return _negative(feval(clause[3], fbox)[1], clause[1])
        if clause[2] is None: clause[2] = [diff(clause[0], i) for i in range(len(fbox))]
        if clause[4] is None: clause[4] = [_ftree(g) for g in clause[2]]
        return _negative(_fmean_value_upper(clause[3], clause[4], fbox), clause[1])
    except (Undefined, _Inexact, OverflowError, ZeroDivisionError):
        return False

def _endpoint(x):
    assert (isinstance(x, int) and not isinstance(x, bool)) or isinstance(x, str), "box endpoints must be strings or integers"
    return Fr(x)

def replay(cert, fast=False):
    """Re-check a branch-and-bound proof (see the top of this file). Returns the number of leaves; raises
    AssertionError (or ValueError for malformed input) on any failure.
    fast=False: every decision in exact rational arithmetic. fast=True: each leaf is first tried in outward-rounded
    double arithmetic (rigorous as well, several times faster) and only re-checked exactly if that does not prove it."""
    names = list(cert["vars"]); check_vars(names)
    groups = []
    for c in cert["conds"]:
        alts = [c] if isinstance(c, str) else list(c)
        assert alts and all(isinstance(a, str) for a in alts), "a condition is a string or a non-empty list of strings"
        groups.append([list(parse_cond(a, names)) + [None, None, None] for a in alts])   # [e, strict, grad, float e, float grad]
    assert groups, "no conditions"
    root = [(_endpoint(lo), _endpoint(hi)) for lo, hi in cert["box"]]
    assert len(root) == len(names), "box and vars have different lengths"
    assert all(lo <= hi for lo, hi in root), "empty box"
    tree = cert["tree"]; tests = cert.get("leaf_tests"); ng = len(groups)
    assert isinstance(tree, str) and (tests is None or isinstance(tests, str))
    pos = 0; leaves = 0
    froot = None
    if fast and _float_ok():
        froot = [(lo.numerator / lo.denominator, hi.numerator / hi.denominator) for lo, hi in root]
        if not all(Fr(flo) == lo and Fr(fhi) == hi for (flo, fhi), (lo, hi) in zip(froot, root)): froot = None
    stack = [(root, froot)]
    while stack:
        b, fb = stack.pop()
        assert pos < len(tree), "tree ends early"
        ch = tree[pos]; pos += 1
        if ch == "L":
            for gi, g in enumerate(groups):
                if tests is None: d = 0
                else:
                    assert leaves * ng + gi < len(tests), "leaf_tests too short"
                    d = int(tests[leaves * ng + gi], 36)
                assert d // 2 < len(g), "leaf_tests names an alternative that does not exist"
                if fb is not None and _fcheck(g[d // 2], fb, d % 2): continue
                assert check_clause(g[d // 2], b, d % 2), "condition not proven on a leaf"
            leaves += 1
        else:
            assert ch in "0123456789abcdefghijklmnopqrstuvwxyz", "bad tree symbol"
            k = int(ch, 36)
            assert k < len(b), "split of a variable that does not exist"
            lo, hi = b[k]
            assert lo < hi, "split of a zero-width variable"
            mid = (lo + hi) / 2
            left = list(b); left[k] = (lo, mid); right = list(b); right[k] = (mid, hi)
            fl = fr = None
            if fb is not None:
                try:
                    fm = _fmid(fb[k][0], fb[k][1])       # exact, so the float box stays equal to the exact box
                    fl = list(fb); fl[k] = (fb[k][0], fm); fr = list(fb); fr[k] = (fm, fb[k][1])
                except _Inexact: pass
            stack.append((right, fr)); stack.append((left, fl))     # preorder: left subtree first
    assert pos == len(tree), "tree has trailing symbols"
    assert tests is None or len(tests) == leaves * ng, "leaf_tests has the wrong length"
    return leaves

def _describe(cert):
    """the statement of a certificate, as text"""
    lines = ["  for all " + ", ".join("%s in [%s, %s]" % (v, lo, hi) for v, (lo, hi) in zip(cert["vars"], cert["box"])) + ":"]
    for c in cert["conds"]:
        lines.append("    " + (c if isinstance(c, str) else "  or  ".join(c)))
    return "\n".join(lines)

def main(argv):
    import json
    import time
    fast = "--fast" in argv
    paths = [a for a in argv if a != "--fast"]
    if not paths:
        print(__doc__); return 2
    status = 0
    for path in paths:
        t0 = time.time()
        try:
            with open(path) as f: cert = json.load(f)
            n = replay(cert, fast=fast)
        except (AssertionError, ValueError, KeyError, IndexError, TypeError, OSError, RecursionError) as ex:
            print("%s: REJECTED (%s: %s)" % (path, type(ex).__name__, ex)); status = 1; continue
        print("%s: PROVEN, replayed %d leaves in %.2f s (%s)" % (path, n, time.time() - t0, "float filter + exact" if fast else "exact rational arithmetic"))
        print(_describe(cert))
    return status

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
