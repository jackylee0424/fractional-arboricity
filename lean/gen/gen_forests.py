"""Order the forests of an LP cover (<witness>.cover.json) for the Lean `ForestCert`:
each vertex has at most one neighbour later in its list (leaf-pruning order).
Untrusted helper; prints a Lean list of (forest, numerator) pairs over the common denominator.
Usage: python gen_forests.py <witness.json> <cover.json>"""
import json, sys, math
from fractions import Fraction
W = json.load(open(sys.argv[1])); C = json.load(open(sys.argv[2]))
adj = {i: set() for i in range(W["n"])}
for a, b in W["edges"]: adj[a].add(b); adj[b].add(a)
xs = [Fraction(c["x"]) for c in C["cover"]]
D = math.lcm(*(x.denominator for x in xs))
out = []
for c, x in zip(C["cover"], xs):
    rest = set(c["forest"]); order = []
    while rest:
        v = min(u for u in rest if len(adj[u] & rest) <= 1)   # a leaf (or isolated) vertex
        order.append(v); rest.remove(v)
    out.append(f"([{', '.join(map(str, order))}], {int(x * D)})")
print(f"-- denominator {D}, total {sum(xs)}")
print("[" + ",\n ".join(out) + "]")
