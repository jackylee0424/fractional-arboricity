"""Independent check that G5Bkkp/Data.lean copies the JSON files exactly.

usage (any Python 3, from girth5/lean):
  python check_data.py G5Bkkp/Data.lean ../witnesses/B11.json ../witnesses/G7.json

Checks: the sha256 of both JSON files appear in the Data.lean header; `EB` equals the block's
edge list and `E79` the witness edge list (same order); `W79` equals the JSON weights times
1211 (exact fractions); 1211 is the common denominator.
"""
import hashlib
import json
import re
import sys
from fractions import Fraction
from math import lcm

lean, bpath, wpath = sys.argv[1:4]
src = open(lean, encoding="utf-8").read()


def block(name):
    m = re.search(r"def " + name + r" : [^\n]*:=\s*\n(.*?)(?=\n\n|\n/--|\nend )", src, re.S)
    return m.group(1)


def pairs(txt):
    return [(int(a), int(b)) for a, b in re.findall(r"\((-?\d+), (-?\d+)\)", txt)]


ok = True
for path, name in [(bpath, "block"), (wpath, "witness")]:
    raw = open(path, "rb").read()
    h = hashlib.sha256(raw).hexdigest()
    print(name, "sha256", h, "in header:", h in src)
    ok &= h in src
B = json.load(open(bpath))
W = json.load(open(wpath))
EB = pairs(block("EB"))
E79 = pairs(block("E79"))
W79 = [int(x) for x in re.findall(r"\d+", block("W79"))]
ok &= EB == [tuple(e) for e in B["edges"]]
ok &= E79 == [tuple(e) for e in W["edges"]]
wq = [Fraction(x) for x in W["weights"]]
D = lcm(*[x.denominator for x in wq])
ok &= D == 1211 and W79 == [int(x * D) for x in wq] and all(x * D == int(x * D) for x in wq)
print("EB", len(EB), "E79", len(E79), "W79", len(W79), "sum", sum(W79), "scale", D)
print("DATA OK" if ok else "DATA MISMATCH")
sys.exit(0 if ok else 1)
