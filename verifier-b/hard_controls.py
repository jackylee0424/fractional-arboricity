"""Reproducible synthetic controls. Run one size per process for peak RSS."""
from fractions import Fraction
import json
from random import Random
from time import perf_counter

from memory_limit import install
from verify import verify


def hubs(n, seed):
    rng = Random(seed)
    labels = list(range(n))
    rng.shuffle(labels)
    blocks = []
    k = max(1, (n - 2) // 9)
    start = 2
    for i in range(k):
        count = (n - 2) // k + (i < (n - 2) % k)
        # Three pentagons in an outerplanar strip, sharing successive edges.
        edges = [(0,1),(1,2),(2,3),(3,4),(4,0),(2,5),(5,6),(6,7),
                 (7,3),(6,8),(8,9),(9,10),(10,7)]
        for v in range(11, count + 2):
            u, w = edges.pop(rng.randrange(len(edges)))
            edges.extend([(u,v),(v,w)])
        ids = iter(labels[start:start + count])
        mapping = [labels[0] if v == 0 else labels[1] if v == 9 else next(ids)
                   for v in range(count + 2)]
        blocks.append((mapping, edges))
        start += count
    data = dict(claim="bkkp-vaf-violation", n=n,
                edges=[[vs[u], vs[v]] for vs, edges in blocks for u, v in edges],
                weights=[str(Fraction(rng.randrange(1, 50), rng.randrange(2, 19))) for _ in labels])
    return data, blocks


def oracle(data, blocks):
    # Condition on the two hubs. Enumerate every local interior subset,
    # testing edges by union-find. Designate each possible path-bearing
    # block in turn, then optimize all other blocks independently.
    weights = list(map(Fraction, data["weights"]))
    best = 0
    for hubs_mask in (0, 1, 1 << 9, 1 | (1 << 9)):
        tables = []
        for vs, edges in blocks:
            scores = [None, None]
            for mask in range(1 << len(vs)):
                if mask & (1 | (1 << 9)) != hubs_mask:
                    continue
                parent = list(range(len(vs)))

                def root(v):
                    while parent[v] != v:
                        v = parent[v]
                    return v

                for u, v in edges:
                    if mask >> u & mask >> v & 1:
                        a, b = root(u), root(v)
                        if a == b:
                            break
                        parent[a] = b
                else:
                    joined = root(0) == root(9)
                    score = sum(weights[w] for v, w in enumerate(vs)
                                if v not in (0, 9) and mask >> v & 1)
                    if scores[joined] is None or score > scores[joined]:
                        scores[joined] = score
            tables.append(scores)
        hub_score = sum(weights[vs[v]] for v in (0, 9) if hubs_mask >> v & 1)
        for allowed in range(len(blocks)):
            best = max(best, hub_score + sum(max(x for x in pair if x is not None)
                       if i == allowed else pair[0] for i, pair in enumerate(tables)))
    return best


def random_planar(n):
    # Insert vertices into random triangular faces, then retain a random
    # maximal subset of these edges subject to girth >= 5.
    rng = Random(823 + n)
    faces = [(0, 1, 2)]
    edges = [(0, 1), (1, 2), (2, 0)]
    for v in range(3, n):
        a, b, c = faces.pop(rng.randrange(len(faces)))
        edges.extend((v, u) for u in (a, b, c))
        faces.extend([(a,b,v), (b,c,v), (c,a,v)])
    rng.shuffle(edges)
    adj = [set() for _ in range(n)]
    kept = []
    for u, v in edges:
        near = {u}
        for _ in range(3):
            near |= set().union(*(adj[w] for w in near))
        if v not in near:
            kept.append((u,v))
            adj[u].add(v)
            adj[v].add(u)
    return dict(claim="bkkp-vaf-violation", n=n, edges=kept,
                weights=[str(Fraction(rng.randrange(1,30), rng.randrange(1,20))) for _ in adj])


if __name__ == "__main__":
    import resource
    import sys
    install()
    n = int(sys.argv[1])
    data, _ = hubs(n, 984 + n)
    raw = json.dumps(data).encode()
    start = perf_counter()
    verdict = verify(raw)
    assert verdict["planar"] and verdict["triangle_free"]
    print(n, len(data["edges"]), perf_counter() - start,
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, verdict["max_forest"])
