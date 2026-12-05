# Independent exact check written by the referee (GPT-6.2 Astra) for REVIEW.md; stdlib only.
# Prints: D, k, vertices, edges, exact max forest weight M, claimed bound. Usage: python referee_check.py
"""Exact forest optimization by enumerating all non-leaf-level choices."""
from fractions import Fraction as Q
from itertools import combinations


def build(d, k):
    # Each vertex at depth h has weight 1/((2d+1) k**h).
    scale = (2*d + 1) * k**d
    weights = [k**d, k**d]
    edges = []
    terminals = [(0, 1)]
    for h in range(1, d + 1):
        following = []
        leaf_start = len(weights)
        for p, q in terminals:
            start = len(weights)
            count = k if h == d else 2*k
            for v in range(start, start + count):
                weights.append(k**(d-h))
                edges.extend([(p, v), (q, v)])
            if h < d:
                following.extend((v, v+1) for v in range(start, start+count, 2))
        terminals = following
    assert sum(weights) == scale
    return weights, edges, leaf_start


def optimum(weights, edges, first):
    internal = [(u, v) for u, v in edges if v < first]
    neighbors = [[] for _ in weights[first:]]
    for u, v in edges:
        if v >= first:
            neighbors[v-first].append(u)
    best = 0
    for size in range(first+1):
        for subset in combinations(range(first), size):
            chosen = set(subset)
            parent = list(range(first))

            def root(v):
                while parent[v] != v:
                    v = parent[v]
                return v

            def join(u, v):
                a, b = root(u), root(v)
                if a == b:
                    return False
                parent[a] = b
                return True

            if any(not join(u, v) for u, v in internal
                   if u in chosen and v in chosen):
                continue
            score = sum(weights[v] for v in chosen)
            for i, (u, v) in enumerate(neighbors):
                if u not in chosen or v not in chosen or join(u, v):
                    score += weights[first+i]
            best = max(best, score)
    return Q(best, sum(weights))


if __name__ == '__main__':
    for d, k in [(2, 2), (2, 3), (3, 2), (2, 5)]:
        weights, edges, first = build(d, k)
        value = optimum(weights, edges, first)
        bound = Q(d+1, 2*d+1) + Q(d, k)
        print(d, k, len(weights), len(edges), value, bound)
        assert value <= bound
