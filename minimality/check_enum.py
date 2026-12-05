"""Re-run the graph enumeration (tfenum_lib.py) and check that results/mincert-<n>.jsonl
contains exactly the graphs it produces: every connected triangle-free planar graph on n
vertices that is edge-maximal (triangle-free planar) and has minimum degree >= 2, each
exactly once up to isomorphism.

This ties the certificates checked by check_mincert.py to the enumeration. It does NOT
independently prove that the enumeration is complete (see README.md).

usage: check_enum.py NMAX      (e.g. check_enum.py 11; about 3 minutes)
needs networkx
"""
import json
import os
import sys

import networkx as nx

from tfenum_lib import enumerate_levels, is_maximal

HERE = os.path.dirname(os.path.abspath(__file__))
NMAX = int(sys.argv[1])

ok = True
for n, level in enumerate_levels(NMAX):
    path = os.path.join(HERE, "results", f"mincert-{n}.jsonl")
    stored = []
    for line in open(path):
        r = json.loads(line)
        G = nx.Graph()
        G.add_nodes_from(range(r["n"]))
        G.add_edges_from(map(tuple, r["edges"]))
        stored.append(G)
    enum = [G for G in level if min(d for _, d in G.degree()) >= 2 and is_maximal(G)]
    buckets = {}
    for i, G in enumerate(stored):
        buckets.setdefault(tuple(sorted(d for _, d in G.degree())), []).append(i)
    used = set()
    for G in enum:
        cands = buckets.get(tuple(sorted(d for _, d in G.degree())), [])
        hit = [i for i in cands if i not in used and nx.is_isomorphic(G, stored[i])]
        if not hit:
            print(f"n={n}: an enumerated graph is missing from {os.path.basename(path)}")
            ok = False
            break
        used.add(hit[0])
    match = len(enum) == len(stored) == len(used)
    ok &= match
    print(f"n={n}: {len(level)} connected triangle-free planar graphs; {len(enum)} edge-maximal "
          f"with min degree >= 2; {len(stored)} stored; {'MATCH' if match else 'MISMATCH'}", flush=True)
print("ALL MATCH" if ok else "MISMATCH")
sys.exit(0 if ok else 1)
