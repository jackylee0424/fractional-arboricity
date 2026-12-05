"""Graph generators for tests and timing (not used by verify.py).

All generators return (n, edges) with edges as sorted pairs.
"""

import json
import random


def norm(edges):
    return sorted(set((min(u, v), max(u, v)) for u, v in edges))


def cube():
    return 8, norm((i, i ^ (1 << b)) for i in range(8) for b in range(3))


def hypercube(d):
    n = 1 << d
    return n, norm((i, i ^ (1 << b)) for i in range(n) for b in range(d))


def gen_petersen(nn, k):
    """Generalised Petersen graph GP(nn, k); GP(10,2) is the dodecahedron."""
    E = []
    for i in range(nn):
        E.append((i, (i + 1) % nn))
        E.append((i, nn + i))
        E.append((nn + i, nn + (i + k) % nn))
    return 2 * nn, norm(E)


def dodecahedron():
    return gen_petersen(10, 2)


def petersen():
    return gen_petersen(5, 2)


def cycle(n):
    return n, norm((i, (i + 1) % n) for i in range(n))


def complete(n):
    return n, norm((i, j) for i in range(n) for j in range(i + 1, n))


def complete_bipartite(a, b):
    return a + b, norm((i, a + j) for i in range(a) for j in range(b))


def grid(r, c):
    E = []
    for i in range(r):
        for j in range(c):
            v = i * c + j
            if j + 1 < c:
                E.append((v, v + 1))
            if i + 1 < r:
                E.append((v, v + c))
    return r * c, norm(E)


def random_tree(n, rng):
    return n, norm((i, rng.randrange(i)) for i in range(1, n))


def random_quadrangulation(n, rng, flips=None):
    """Random simple quadrangulation of the sphere with n >= 4 vertices.

    Grow from a 4-cycle by inserting a degree-2 vertex into a random face
    (joined to two opposite corners), then randomise by quadrangular edge
    flips (remove edge uv shared by faces [u,v,p,q] and [v,u,r,s]; the
    hexagon v,p,q,u,r,s gets the diagonal p-r or q-s).  Faces are kept as
    oriented 4-cycles; the result is checked to be a quadrangulation by
    counting (m = 2n - 4, bipartite, each edge in two faces)."""
    assert n >= 4
    faces = [[0, 1, 2, 3], [3, 2, 1, 0]]
    edges = {(0, 1), (1, 2), (2, 3), (0, 3)}
    for x in range(4, n):
        fi = rng.randrange(len(faces))
        f = faces[fi]
        k = rng.randrange(2)
        a, b, c, d = f[k:] + f[:k]
        # face a,b,c,d -> a,b,c,x and a,x,c,d
        faces[fi] = [a, b, c, x]
        faces.append([a, x, c, d])
        edges.add((min(a, x), max(a, x)))
        edges.add((min(c, x), max(c, x)))
    if flips is None:
        flips = 4 * n
    return flip_randomize(n, sorted(edges), faces, rng, flips, mindeg=2)


def flip_randomize(n, E, faces, rng, flips, mindeg=2):
    """Random quadrangular edge flips on a quadrangulation given with
    oriented faces; degrees never drop below `mindeg`."""
    edges = set(E)
    faces = [list(f) for f in faces]
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    for _ in range(flips):
        fi = rng.randrange(len(faces))
        f = faces[fi]
        k = rng.randrange(4)
        f = f[k:] + f[:k]
        u, v, p, q = f
        gj = None
        for j, g in enumerate(faces):
            if j == fi:
                continue
            for t in range(4):
                if g[t] == v and g[(t + 1) % 4] == u:
                    gj = j
                    g2 = g[t:] + g[:t]
                    break
            if gj is not None:
                break
        if gj is None:
            continue
        _, _, r, s = g2  # g2 = [v, u, r, s]
        hexa = [v, p, q, u, r, s]
        if len(set(hexa)) != 6:
            continue
        if rng.randrange(2):
            x, y = p, r
            nf1, nf2 = [p, q, u, r], [r, s, v, p]
        else:
            x, y = q, s
            nf1, nf2 = [q, u, r, s], [s, v, p, q]
        e = (min(x, y), max(x, y))
        if e in edges:
            continue
        if deg[u] <= mindeg or deg[v] <= mindeg:
            continue
        edges.discard((min(u, v), max(u, v)))
        edges.add(e)
        deg[u] -= 1
        deg[v] -= 1
        deg[x] += 1
        deg[y] += 1
        faces[fi] = nf1
        faces[gj] = nf2
    E = sorted(edges)
    assert len(E) == 2 * n - 4
    darts = {}
    for f in faces:
        for i in range(4):
            d = (f[i], f[(i + 1) % 4])
            assert d not in darts
            darts[d] = 1
    assert len(darts) == 2 * len(E)
    return n, E


def box_surface(a, b, c):
    """Surface grid of an a x b x c box: a quadrangulation, min degree 3."""
    pts = [(x, y, z) for x in range(a + 1) for y in range(b + 1) for z in range(c + 1)
           if x in (0, a) or y in (0, b) or z in (0, c)]
    idx = {p: i for i, p in enumerate(pts)}
    mx = (a, b, c)
    E = []
    for p in pts:
        for i in range(3):
            q = list(p)
            q[i] += 1
            q = tuple(q)
            if q not in idx:
                continue
            if any(j != i and p[j] == q[j] and p[j] in (0, mx[j]) for j in range(3)):
                E.append((idx[p], idx[q]))
    return len(pts), norm(E)


def faces_of(n, E):
    """Oriented faces of the (unique if 3-connected) plane embedding, via the
    verifier's embedding routine (generator use only)."""
    import verify
    adj = verify._adj_from_edges(n, E)
    rot = verify.dmp_planar_rotation(n, adj)
    nxt = {}
    for v in range(n):
        seq = rot[v]
        for i, u in enumerate(seq):
            nxt[(v, u)] = seq[(i + 1) % len(seq)]
    seen = set()
    faces = []
    for u, v in E:
        for d0 in ((u, v), (v, u)):
            if d0 in seen:
                continue
            f = []
            d = d0
            while d not in seen:
                seen.add(d)
                f.append(d[0])
                a, b = d
                d = (b, nxt[(b, a)])
            faces.append(f)
    return faces


def random_quadrangulation_mindeg3(base, rng, flips):
    """Randomly flipped box-surface quadrangulation keeping min degree 3."""
    n, E = box_surface(*base)
    return flip_randomize(n, E, faces_of(n, E), rng, flips, mindeg=3)


def random_planar_trianglefree(n, rng, keep=0.85):
    """Random spanning-ish subgraph of a random quadrangulation."""
    n, E = random_quadrangulation(max(n, 4), rng)
    E = [e for e in E if rng.random() < keep]
    return n, norm(E)


def random_weights(n, rng, kind="mixed"):
    out = []
    for _ in range(n):
        if kind == "uniform":
            out.append("1")
        elif kind == "small":
            out.append(str(rng.randrange(0, 4)))
        else:
            p = rng.randrange(0, 12)
            q = rng.randrange(1, 7)
            out.append("%d/%d" % (p, q) if q > 1 else str(p))
    if all(w in ("0", "0/1") or w.startswith("0/") for w in out):
        out[0] = "1"
    return out


def witness(n, edges, weights=None, note=None):
    if weights is None:
        weights = ["1"] * n
    d = {"claim": "bkkp-vaf-violation", "n": n,
         "edges": [list(e) for e in edges], "weights": list(weights)}
    if note:
        d["note"] = note
    return d


def dumps(d):
    return json.dumps(d).encode("utf-8")
