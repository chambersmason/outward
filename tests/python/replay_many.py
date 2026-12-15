"""usage: replay_many.py <certs.json> <directory of replay.py>; prints [[exact, fast], ...] (leaf count or error text)"""
import importlib.util, json, sys
spec = importlib.util.spec_from_file_location("replay", sys.argv[2] + "/replay.py")
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
out = []
for cert in json.load(open(sys.argv[1])):
    row = []
    for fast in (False, True):
        try:
            row.append(m.replay(cert, fast=fast))
        except (AssertionError, ValueError, KeyError, IndexError, TypeError) as e:
            row.append("%s: %s" % (type(e).__name__, e))
    out.append(row)
print(json.dumps(out))
