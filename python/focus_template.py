#!/usr/bin/env python3
"""__TITLE__

A weak-focus certificate, assembled from python/focus_template.py of the outward project and a
problem file (`outward assemble`). Standard library only; exact rational arithmetic with outward
rounding to a fixed denominator, so no floating-point behaviour is trusted in any decision.

Setting: a planar polynomial vector field with an equilibrium at the origin and rational linear part
u' = a u + b v, v' = c u - a v of centre type. Its coefficients depend on unknown parameters P, which
range over the box of radius RADIUS around CENTER.

What this script checks:
 1. The focal values eta_1..eta_K (dV/dt = sum eta_k V2^(k+1), Lyapunov's method; K = number of
    unknowns + 1) are enclosed on the box, together with their derivatives with respect to the
    unknowns, by interval forward-mode differentiation.
 2. Krawczyk's test for the map (eta_1..eta_{K-1}): the Krawczyk operator maps the box into its
    interior. Hence there is exactly one parameter point in the box where eta_1 = ... = eta_{K-1} = 0,
    and the Jacobian of (eta_1..eta_{K-1}) with respect to the unknowns is nonsingular there.
 3. The enclosure of eta_K on the box does not contain 0. So at that point the origin is a weak
    focus of order exactly K.
 4. The problem-specific conditions `checks` hold on the whole box.

What it does not check: the step from "weak focus of order K with independent focal values" to
"K small-amplitude limit cycles after perturbation" is the classical bifurcation argument and has to
be supplied by the accompanying text for the family at hand.

The last line of output is {"certified": true, "weak_focus_order": K} only if every test passes.
Otherwise the script prints NOT CERTIFIED and exits with status 1: a failed test proves nothing.
"""
import json
from fractions import Fraction as Fr

DEN = 10 ** 90
def rdown(q): return Fr((q.numerator * DEN) // q.denominator, DEN)
def rup(q): return Fr(-((-q.numerator * DEN) // q.denominator), DEN)
class Iv:
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi=None):
        self.lo = lo if isinstance(lo, Fr) else Fr(lo); self.hi = self.lo if hi is None else (hi if isinstance(hi, Fr) else Fr(hi))
        assert self.lo <= self.hi
    def __add__(s, o):
        if not isinstance(o, Iv): o = Iv(o)
        return Iv(rdown(s.lo + o.lo), rup(s.hi + o.hi))
    __radd__ = __add__
    def __neg__(s): return Iv(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-(o if isinstance(o, Iv) else Iv(o)))
    def __rsub__(s, o): return Iv(o) + (-s)
    def __mul__(s, o):
        if not isinstance(o, Iv):
            o = Fr(o)
            return Iv(rdown(s.lo * o), rup(s.hi * o)) if o >= 0 else Iv(rdown(s.hi * o), rup(s.lo * o))
        p = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi)
        return Iv(rdown(min(p)), rup(max(p)))
    __rmul__ = __mul__
    def inside(s, o): return o.lo < s.lo and s.hi < o.hi
    def pos(s): return s.lo > 0
    def neg(s): return s.hi < 0
    def __repr__(s): return "[%.10g, %.10g]" % (float(s.lo), float(s.hi))
ZERO = Iv(0)
class AD:
    __slots__ = ("v", "g")
    def __init__(self, v, g): self.v = v; self.g = g
    @staticmethod
    def c(x, n): return AD(x if isinstance(x, Iv) else Iv(x), [ZERO] * n)
    def __add__(s, o):
        if not isinstance(o, AD): return AD(s.v + o, s.g)
        return AD(s.v + o.v, [a + b for a, b in zip(s.g, o.g)])
    __radd__ = __add__
    def __neg__(s): return AD(-s.v, [-a for a in s.g])
    def __sub__(s, o): return s + (-o if isinstance(o, AD) else -Fr(o))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, AD): return AD(s.v * o, [a * o for a in s.g])
        return AD(s.v * o.v, [s.v * b + o.v * a for a, b in zip(s.g, o.g)])
    __rmul__ = __mul__

def inverse(M):
    n = len(M); A = [row[:] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]

def focal(F, G, K, n, lin):
    """F[d], G[d] (d >= 2): lists of AD; lin = (a, b, c) rational with d = -a. Returns eta_1..eta_K (AD)."""
    a, b, c = lin; d = -a
    assert c != 0 and -a * a - b * c > 0, "linear part must be a centre type"
    s = 1 if c > 0 else -1
    V2c = [Fr(s) * c / 2, -Fr(s) * a, -Fr(s) * b / 2]
    V = {2: [AD.c(x, n) for x in V2c]}; eta = []; rp = V2c[:]
    deg = max(F)
    for m in range(3, 2 * K + 3):
        R = [AD.c(0, n) for _ in range(m + 1)]
        for j in range(2, deg + 1):
            src = m + 1 - j
            if src in V and j in F:
                v = V[src]; mm = len(v) - 1
                vu = [v[i] * (mm - i) for i in range(mm)]; vv = [v[i + 1] * (i + 1) for i in range(mm)]
                for i, x in enumerate(vu):
                    for t, y in enumerate(F[j]): R[i + t] = R[i + t] + x * y
                for i, x in enumerate(vv):
                    for t, y in enumerate(G[j]): R[i + t] = R[i + t] + x * y
        D = [[Fr(0)] * (m + 1) for _ in range(m + 1)]
        for i in range(m + 1):
            if m - i > 0: D[i][i] += (m - i) * a; D[i + 1][i] += (m - i) * b
            if i > 0: D[i - 1][i] += i * c; D[i][i] += i * d
        if m % 2 == 1:
            T = inverse(D)
            V[m] = [sum((R[j] * (-T[i][j]) for j in range(m + 1) if T[i][j] != 0), AD.c(0, n)) for i in range(m + 1)]
        else:
            rp2 = [Fr(0)] * (len(rp) + 2)
            for i, x in enumerate(rp):
                for t, y in enumerate(V2c): rp2[i + t] += x * y
            rp = rp2
            T = inverse([D[i][:] + [-rp[i]] for i in range(m + 1)] + [rp[:] + [Fr(0)]])
            sol = [sum((R[j] * (-T[i][j]) for j in range(m + 1) if T[i][j] != 0), AD.c(0, n)) for i in range(m + 2)]
            V[m] = sol[:m + 1]; eta.append(sol[m + 1])
    return eta

def float_inverse(A):
    n = len(A); M = [row[:] + [float(i == j) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c])); M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c:
                f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]

# ---------------------------------------------------------------- problem-specific part
__PROBLEM__

# ---------------------------------------------------------------- driver
def main():
    names = list(UNKNOWNS); n = len(names); K = n + 1; rho = Fr(RADIUS)
    cen = {k: Fr(v) for k, v in CENTER.items()}
    def params(box):
        out = {}
        for i, k in enumerate(names):
            v = Iv(cen[k] - rho, cen[k] + rho) if box else Iv(cen[k])
            out[k] = AD(v, [Iv(int(j == i)) for j in range(n)])
        return out
    F0, G0, lin = field(params(False), n)
    eta0 = focal(F0, G0, K, n, lin)
    FX, GX, lin2 = field(params(True), n)
    assert lin2 == lin, "the linear part must not depend on the unknowns"
    etaX = focal(FX, GX, K, n, lin)
    G0v = [eta0[i].v for i in range(n)]
    JX = [[etaX[i].g[j] for j in range(n)] for i in range(n)]
    Y = [[Fr(round(x * 2 ** 60)) / 2 ** 60 for x in row] for row in float_inverse([[float((JX[i][j].lo + JX[i][j].hi) / 2) for j in range(n)] for i in range(n)])]
    box = [Iv(-rho, rho) for _ in range(n)]
    Kx = []
    for i in range(n):
        acc = Iv(0)
        for j in range(n): acc = acc - G0v[j] * Y[i][j]
        for j in range(n):
            mij = Iv(int(i == j))
            for l in range(n): mij = mij - JX[l][j] * Y[i][l]
            acc = acc + mij * box[j]
        Kx.append(acc)
    kraw = all(Kx[i].inside(box[i]) for i in range(n))
    etaK = etaX[n].v
    cbox = {k: Iv(cen[k] - rho, cen[k] + rho) for k in names}
    cl = checks(cbox)
    print(TITLE)
    print("unknowns:", ", ".join(names), " box radius:", float(rho))
    print("Krawczyk test for eta_1..eta_%d:" % n, kraw)
    print("eta_%d on the box:" % K, etaK)
    for name, ok in cl: print("  %-46s %s" % (name, ok))
    ok = kraw and (etaK.pos() or etaK.neg()) and all(o for _, o in cl)
    if not ok:
        # fail closed: a failed test proves nothing, so no result line is printed
        print("NOT CERTIFIED: at least one test above failed; no claim is printed")
        raise SystemExit(1)
    print("certified: a weak focus of order exactly %d in the box, with independent focal values" % K)
    print(json.dumps({"certified": True, "weak_focus_order": K}))

if __name__ == "__main__":
    main()
