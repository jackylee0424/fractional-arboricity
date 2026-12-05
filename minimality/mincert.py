"""Exact minimality certificates: for every edge-maximal triangle-free planar
graph with min degree >= 2 on n <= NMAX vertices (same enumeration as
tfenum.py), store an exact fractional cover by induced forests with
sum x <= 8/5, i.e. a proof that va_f <= 8/5; or record the graph as a
violator.  Output: results/mincert-<n>.jsonl, one record per graph.
usage: mincert.py NMAX
needs networkx, numpy, scipy and build/vafcore.so:
    mkdir -p build && g++ -O3 -march=native -shared -fPIC -o build/vafcore.so vafcore.cpp
(untrusted generator; check_mincert.py and check_enum.py re-check its output)
"""
import json
import sys
import time
from fractions import Fraction

import networkx as nx

import vafx
from tfenum_lib import enumerate_levels, is_maximal

NMAX = int(sys.argv[1])
BOUND = Fraction(8, 5)


def exact_cover(n, E):
    for seed in range(5):
        r = vafx.vaf(n, E, seed=seed)
        ex = vafx.exact_value(r)
        up = ex.get("upper")
        if up is not None and (up <= BOUND or ex["lower"] > BOUND):
            return ex
    return ex


for n, level in enumerate_levels(NMAX):
    t0 = time.time()
    cnt = viol = fail = 0
    with open(f"results/mincert-{n}.jsonl", "w") as f:
        for G in level:
            if min(d for _, d in G.degree()) < 2 or not is_maximal(G):
                continue
            cnt += 1
            E = list(G.edges())
            ex = exact_cover(n, E)
            rec = {"n": n, "edges": E, "lower": str(ex["lower"]), "upper": str(ex.get("upper"))}
            if ex["lower"] > BOUND:
                viol += 1
                rec["status"] = "VIOLATOR"
                rec["weights"] = [str(q) for q in ex["y"]]
            elif ex.get("upper") is not None and ex["upper"] <= BOUND:
                rec["status"] = "COVER"
                rec["cover"] = [[vafx.bits(S), f"{c.numerator}/{c.denominator}"] for S, c in ex["x"].items()]
            else:
                fail += 1
                rec["status"] = "UNRESOLVED"
            f.write(json.dumps(rec) + "\n")
    print(f"n={n}: {len(level)} connected, {cnt} maximal mindeg>=2; covers {cnt-viol-fail}, "
          f"violators {viol}, unresolved {fail} ({time.time()-t0:.0f}s)", flush=True)
