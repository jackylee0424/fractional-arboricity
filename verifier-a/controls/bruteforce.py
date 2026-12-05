"""Independent brute force for max_F y(F) over ALL vertex subsets.

Shares no code with verify.py.  Exact (fractions.Fraction).  Practical up
to n = 20 (2^20 subsets).

    python bruteforce.py witness.json      -> prints total, max, ratio
"""

import json
import sys
from fractions import Fraction


def is_acyclic(mask, n, edges):
    """Union-find over the edges with both ends in `mask`."""
    parent = list(range(n))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in edges:
        if (mask >> u) & 1 and (mask >> v) & 1:
            a, b = root(u), root(v)
            if a == b:
                return False
            parent[a] = b
    return True


def brute_max_forest(n, edges, weights):
    """Returns (max weight, lexicographically-first maximising mask)."""
    weights = [Fraction(w) for w in weights]
    best = None
    best_mask = None
    for mask in range(1 << n):
        if not is_acyclic(mask, n, edges):
            continue
        w = sum((weights[i] for i in range(n) if (mask >> i) & 1), Fraction(0))
        if best is None or w > best:
            best, best_mask = w, mask
    return best, best_mask


def ratio_of(n, edges, weights):
    total = sum((Fraction(w) for w in weights), Fraction(0))
    best, _ = brute_max_forest(n, edges, weights)
    return total, best, total / best


def fstr(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8") as fh:
        d = json.load(fh)
    t, b, r = ratio_of(d["n"], [tuple(e) for e in d["edges"]], d["weights"])
    print(json.dumps({"total": fstr(t), "max_forest": fstr(b), "ratio": fstr(r)}))
