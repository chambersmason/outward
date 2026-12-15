"""Tests of python/focus_template.py. usage: check_focus.py <focus_template.py> <problem.py>
1. the interval class rounds outward (random comparison with exact fractions);
2. the test problem certifies a weak focus of order 2;
3. the same problem with a shifted centre (no zero in the box) fails closed: exit status 1, no result line."""
import os, subprocess, sys, tempfile, random
from fractions import Fraction as Fr
tpl = open(sys.argv[1]).read(); prob = open(sys.argv[2]).read()
def assemble(problem): return tpl.replace("__PROBLEM__", problem).replace("__TITLE__", "test")
# 1. interval class
ns = {"__name__": "focus_under_test"}
exec(compile(assemble(prob), "run.py", "exec"), ns)
Iv, AD = ns["Iv"], ns["AD"]
rnd = random.Random(1)
def rq(): return Fr(rnd.randint(-10**6, 10**6), rnd.randint(1, 10**6)) * Fr(10) ** rnd.randint(-95, 3)
for _ in range(3000):
    a, b, c, d = sorted([rq(), rq()]) + sorted([rq(), rq()])
    x, y = Iv(a, b), Iv(c, d); s = [a + (b - a) * Fr(k, 4) for k in range(5)]; t = [c + (d - c) * Fr(k, 4) for k in range(5)]
    for u in s:
        for v in t:
            for name, r, exact in (("add", x + y, u + v), ("sub", x - y, u - v), ("mul", x * y, u * v), ("smul", x * v, u * v), ("rsub", v - x, v - u)):
                assert r.lo <= exact <= r.hi, (name, a, b, c, d)
assert Iv(Fr(1, 3)).__mul__(Iv(3)).lo <= 1 <= (Iv(Fr(1, 3)) * Iv(3)).hi
assert Iv(1, 2).inside(Iv(0, 3)) and not Iv(1, 2).inside(Iv(1, 3)) and not Iv(1, 2).inside(Iv(0, 2))      # strict interior
assert not Iv(0, 1).pos() and not Iv(-1, 0).neg() and Iv(Fr(1, 10**80), 1).pos()
# product rule: d(x*y) at x in [1,2], y in [3,4]
X = AD(Iv(1, 2), [Iv(1), Iv(0)]); Y = AD(Iv(3, 4), [Iv(0), Iv(1)]); P = X * Y - X * 2 + 1
assert (P.g[0].lo, P.g[0].hi) == (1, 2) and (P.g[1].lo, P.g[1].hi) == (1, 2) and (P.v.lo, P.v.hi) == (3 - 4 + 1, 8 - 2 + 1)
# 2. and 3.
def run(problem):
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "run.py"); open(f, "w").write(assemble(problem))
        r = subprocess.run([sys.executable, "-I", f], capture_output=True, text=True, timeout=300)
        return r.returncode, r.stdout
code, out = run(prob)
assert code == 0 and out.strip().splitlines()[-1] == '{"certified": true, "weak_focus_order": 2}', (code, out[-400:])
good = '"0.58113883008418966599944677221635926685977756966260841342875242639629"'
bad = prob.replace(good, '"0.5811388301"')
assert bad != prob
code, out = run(bad)
assert code == 1 and '"certified"' not in out and "NOT CERTIFIED" in out, (code, out[-400:])
print("focus template ok")
