"""Enumeration core shared by mincert.py (same algorithm as tfenum.py).
Connected triangle-free planar graphs up to isomorphism by vertex addition
(new vertex joined to a nonempty independent set), planarity check, dedup by
degree sequence + WL hash buckets and VF2.  Optional girth >= 5 filter."""
import itertools
import warnings

import networkx as nx

warnings.filterwarnings("ignore")


def key(G):
    return (tuple(sorted(d for _, d in G.degree())), nx.weisfeiler_lehman_graph_hash(G, iterations=3))


def indep_sets(G, girth5=False):
    V = list(G.nodes())
    out = []

    def rec(i, cur, banned):
        if i == len(V):
            if cur:
                out.append(tuple(cur))
            return
        v = V[i]
        rec(i + 1, cur, banned)
        if v not in banned:
            nb = set(G[v])
            if girth5:  # new vertex's neighbours pairwise at distance >= 3
                nb |= {w for u in G[v] for w in G[u]}
            rec(i + 1, cur + [v], banned | nb)
    rec(0, [], frozenset())
    return out


def is_maximal(G, girth5=False):
    for u, v in itertools.combinations(G.nodes(), 2):
        if G.has_edge(u, v):
            continue
        if girth5:
            if nx.has_path(G, u, v) and nx.shortest_path_length(G, u, v) < 4:
                continue
        elif set(G[u]) & set(G[v]):
            continue
        G.add_edge(u, v)
        ok = nx.check_planarity(G)[0]
        G.remove_edge(u, v)
        if ok:
            return False
    return True


def enumerate_levels(nmax, girth5=False):
    G0 = nx.Graph(); G0.add_node(0)
    level = [G0]
    for n in range(2, nmax + 1):
        buckets = {}
        new = []
        for G in level:
            for I in indep_sets(G, girth5):
                H = G.copy()
                H.add_edges_from((n - 1, u) for u in I)
                if not nx.check_planarity(H)[0]:
                    continue
                k = key(H)
                lst = buckets.setdefault(k, [])
                if any(nx.is_isomorphic(H, X) for X in lst):
                    continue
                lst.append(H)
                new.append(H)
        level = new
        yield n, level
