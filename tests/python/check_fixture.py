"""Python side of the parser agreement test. usage: check_fixture.py <expr_cases.json> <directory of replay.py>
For every case written by the Rust test: same accept/reject decision, same tree (sexpr), same derivatives, every
literal inside the Rust enclosure, exact interval evaluation inside the Rust enclosure, and the float filter's
evaluation bit-identical to Rust's."""
import importlib.util, json, struct, sys
from fractions import Fraction as Fr
spec = importlib.util.spec_from_file_location("replay", sys.argv[2] + "/replay.py")
R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)
def f(bits): return struct.unpack("<d", struct.pack("<Q", int(bits)))[0]
def inside(lo, hi, flo, fhi):
    return (flo == float("-inf") or Fr(flo) <= lo) and (fhi == float("inf") or hi <= Fr(fhi))
bad = []; n_ok = 0
for c in json.load(open(sys.argv[1])):
    src, names = c["src"], c["vars"]; tag = "%r %s" % (src[:60], c["kind"])
    try:
        e, strict = R.parse_cond(src, names) if c["kind"] == "cond" else (R.parse(src, names), True)
        ok = True
    except (ValueError, IndexError) as ex:
        ok = False; err = ex
    if ok != c["ok"]: bad.append("%s: Rust %s, Python %s" % (tag, "accepts" if c["ok"] else "rejects", "accepts" if ok else "rejects")); continue
    if not ok: continue
    n_ok += 1
    if R.sexpr(e) != c["sexpr"]: bad.append("%s: tree %s vs Rust %s" % (tag, R.sexpr(e), c["sexpr"]))
    if strict != c["strict"]: bad.append("%s: strictness differs" % tag)
    grads = [R.diff(e, i) for i in range(len(names))]
    if [R.sexpr(g) for g in grads] != c["diff"]: bad.append("%s: derivatives differ" % tag)
    # literals: walk the tree in the same order as Rust
    lits = []
    def walk(t):
        if t[0] == "num": lits.append(t)
        elif t[0] in ("neg", "^"): walk(t[1])
        elif t[0] not in ("int", "var"): walk(t[1]); walk(t[2])
    walk(e)
    if [t[2] for t in lits] != [l[0] for l in c["lits"]]: bad.append("%s: literal lists differ" % tag)
    for t, l in zip(lits, c["lits"]):
        if not inside(t[1], t[1], f(l[1]), f(l[2])): bad.append("%s: literal %s outside the Rust enclosure" % (tag, t[2]))
        if f(l[1]) == f(l[2]) and Fr(f(l[1])) != t[1]: bad.append("%s: literal %s wrongly treated as exact" % (tag, t[2]))
    box = [(Fr(lo), Fr(hi)) for lo, hi in c["box"]]; fbox = [(float(lo), float(hi)) for lo, hi in c["box"]]
    for name, tree, want in [("value", e, c["eval"])] + [("d/dx%d" % i, g, w) for i, (g, w) in enumerate(zip(grads, c["grad_eval"]))]:
        try: got = R.ieval(tree, box)
        except R.Undefined: got = None
        if (got is None) != (want is None): bad.append("%s: %s defined in one language only" % (tag, name)); continue
        if got is None: continue
        if not inside(got[0], got[1], f(want[0]), f(want[1])): bad.append("%s: exact %s not inside the Rust enclosure" % (tag, name))
        try:
            fg = R.feval(R._ftree(tree), fbox)
            if (fg[0], fg[1]) != (f(want[0]), f(want[1])): bad.append("%s: float %s %r differs from Rust %r" % (tag, name, fg, (f(want[0]), f(want[1]))))
            if not inside(got[0], got[1], fg[0], fg[1]): bad.append("%s: exact %s not inside the float enclosure" % (tag, name))
        except (R._Inexact, OverflowError):
            pass
# ---- randomized soundness check of the two leaf tests (exact and float versions) ----
import random
rnd = random.Random(2026); names = ["x", "y", "z"]; n_acc = [0, 0]
atoms = ["x", "y", "z", "2", "0.3", "1/3", "x^2", "y^3", "(x-y)", "(z+1/2)^2", "x*y", "(1+z^2)", "(x-1/4)^4", "z^5"]
for _ in range(250):
    src = ""
    for t in range(rnd.randint(2, 5)):
        if t: src += rnd.choice("+-*-")
        src += rnd.choice(atoms)
        if rnd.random() < 0.2: src += "/(1+y^2)"
    src += " - %d" % rnd.randint(0, 3)
    e = R.parse(src, names); grad = [R.diff(e, i) for i in range(3)]; fe = R._ftree(e); fgrad = [R._ftree(g) for g in grad]
    for _ in range(4):
        box = []
        for i in range(3):
            lo = Fr(rnd.randint(-8, 8), 4); box.append((lo, lo + rnd.choice([Fr(0), Fr(1, 8), Fr(1, 2), Fr(1)])))
        fbox = [(float(a), float(b)) for a, b in box]
        nat = R.ieval(e, box)[1]; mv = R.mean_value_upper(e, grad, box)
        fnat = R.feval(fe, fbox)[1]; fmv = R._fmean_value_upper(fe, fgrad, fbox)
        # exact bounds are never above the outward-rounded ones (this is why a proof found in Rust replays exactly)
        if not (nat <= Fr(fnat) and mv <= Fr(fmv)): bad.append("%s on %s: exact bound above the float bound" % (src, box))
        n_acc[0] += nat < 0; n_acc[1] += mv < 0
        for _ in range(25):
            pt = [(q, q) for q in (rnd.choice([a, b, a + (b - a) * Fr(rnd.randint(0, 16), 16)]) for a, b in box)]
            v = R.ieval(e, pt)[0]
            if v > nat or v > mv: bad.append("%s on %s: value %s at %s exceeds a bound (natural %s, mean value %s)" % (src, box, v, pt, nat, mv)); break
if not (n_acc[0] > 50 and n_acc[1] > 50): bad.append("randomized check accepted too few boxes: %r" % (n_acc,))
if n_ok < 60: bad.append("too few valid cases")
for b in bad: print(b)
sys.exit(1 if bad else 0)
