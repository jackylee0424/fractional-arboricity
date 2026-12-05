"""Independent re-check of results/mincert-<n>.jsonl (does not import vafx):
each graph is simple, planar (networkx), triangle-free, min degree >= 2,
edge-maximal triangle-free planar, pairwise non-isomorphic; each cover uses
induced forests (union-find), covers every vertex >= 1, and sum x <= 8/5.
usage: check_mincert.py N [N ...]      (e.g. check_mincert.py 4 5 6 7 8 9 10 11)
needs networkx"""
import itertools
import json
import os
import sys
from fractions import Fraction

import networkx as nx


def acyclic(S, edges):
    par = {v: v for v in S}

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for u, v in edges:
        if u in par and v in par:
            a, b = f(u), f(v)
            if a == b:
                return False
            par[a] = b
    return True


for N in map(int, sys.argv[1:]):
    recs = [json.loads(l) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", f"mincert-{N}.jsonl"))]
    graphs = []
    worst = Fraction(0)
    for r in recs:
        n, E = r["n"], [tuple(e) for e in r["edges"]]
        G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
        assert G.number_of_nodes() == n == N and G.number_of_edges() == len(E)
        assert all(u != v for u, v in E)
        assert nx.check_planarity(G)[0]
        assert sum(nx.triangles(G).values()) == 0
        assert min(d for _, d in G.degree()) >= 2
        for u, v in itertools.combinations(range(n), 2):
            if G.has_edge(u, v) or set(G[u]) & set(G[v]):
                continue
            G.add_edge(u, v); ok = nx.check_planarity(G)[0]; G.remove_edge(u, v)
            assert not ok, "not maximal"
        if r["status"] == "VIOLATOR":
            # independent brute force over all subsets for the stored weights
            y = [Fraction(t) for t in r["weights"]]
            best = max(sum(y[v] for v in range(n) if S >> v & 1)
                       for S in range(1 << n) if acyclic({v for v in range(n) if S >> v & 1}, E))
            ratio = sum(y) / best
            assert ratio > Fraction(8, 5) and str(ratio) == r["lower"], (ratio, r["lower"])
            print(f"  violator: ratio {ratio} (bipartite={nx.is_bipartite(G)}, m={len(E)}, degrees={sorted(d for _, d in G.degree())})")
            graphs.append(G)
            continue
        assert r["status"] == "COVER", r["status"]
        cov = [Fraction(0)] * n
        tot = Fraction(0)
        for F, x in r["cover"]:
            x = Fraction(x)
            assert x >= 0 and acyclic(set(F), E)
            tot += x
            for v in F:
                cov[v] += x
        assert all(c >= 1 for c in cov) and tot <= Fraction(8, 5)
        worst = max(worst, tot)
        graphs.append(G)
    for G, H in itertools.combinations(graphs, 2):
        if sorted(d for _, d in G.degree()) == sorted(d for _, d in H.degree()):
            assert not nx.is_isomorphic(G, H)
    print(f"n={N}: {len(recs)} graphs OK, all covers valid, max sum x = {worst}")
