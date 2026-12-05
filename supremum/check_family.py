"""Exact sanity checks (stdlib only) for the Lean formalisation in lean/SupBkkp.

Builds G(D,k) exactly as the Lean definitions do (vertex type TV k j, j = D-1),
with the Lean weights and the Lean drawing, and checks:
  * the drawing is a straight-line plane drawing (exact rational arithmetic);
  * the colouring is proper;
  * the max weight of an induced forest is <= (j+2) k^(j+1) + (j+1) k^j (brute force, small cases);
  * the total weight is (2j+3) k^(j+1).
Usage: python check_family.py
"""
from fractions import Fraction as Fr
from itertools import combinations


def build(k, j):
    """Vertices: ('T', s) terminals, or nested tuples. Returns verts, edges, pos, w, col."""
    # gadget vertices of height j, as tuples; positions in the standard frame
    def gadget(j):
        # returns list of (name, pos, weight, colour, istop) and list of edges (name, name|('T',s))
        if j == 0:
            vs = [(('s', i), (Fr(0), c(i)), 1, True, True) for i in range(k)]
            es = [(('T', s), ('s', i)) for i in range(k) for s in (False, True)]
            return vs, es
        ivs, ies = gadget(j - 1)
        vs, es = [], []
        for i in range(k):
            def emb(t):
                return ('b', i, t)
            for s in (False, True):
                vs.append((emb(('T', s)), phi(i, term(s)), k ** j, True, True))
                es.append((('T', False), emb(('T', s))))
                es.append((('T', True), emb(('T', s))))
            for (n, p, wt, cl, _) in ivs:
                vs.append((emb(n), phi(i, p), wt, not cl, False))
            for (a, b) in ies:
                es.append((emb(a), emb(b)))
        return vs, es

    def c(i):
        return Fr(2 * i + 1 - k, 2 * k)

    def phi(i, p):
        u, v = p
        return (v / (8 * k), c(i) + u / (4 * k))

    def term(s):
        return (Fr(1), Fr(0)) if s else (Fr(-1), Fr(0))

    vs, es = gadget(j)
    verts = [('T', False), ('T', True)] + [v[0] for v in vs]
    pos = {('T', False): term(False), ('T', True): term(True)}
    w = {('T', False): k ** (j + 1), ('T', True): k ** (j + 1)}
    col = {('T', False): False, ('T', True): False}
    for (n, p, wt, cl, _) in vs:
        pos[n] = p
        w[n] = wt
        col[n] = cl
    return verts, es, pos, w, col


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_seg(p, a, b):
    return orient(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and \
        min(a[1], b[1]) <= p[1] <= max(a[1], b[1])


def seg_inter(a, b, c, d):
    """Do closed segments ab and cd intersect?"""
    o1, o2, o3, o4 = orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b)
    if ((o1 > 0 and o2 < 0) or (o1 < 0 and o2 > 0)) and ((o3 > 0 and o4 < 0) or (o3 < 0 and o4 > 0)):
        return True
    return on_seg(c, a, b) or on_seg(d, a, b) or on_seg(a, c, d) or on_seg(b, c, d)


def check_plane(verts, es, pos):
    assert len(set(pos[v] for v in verts)) == len(verts), "positions not injective"
    for (a, b) in es:
        for v in verts:
            if v not in (a, b):
                assert not on_seg(pos[v], pos[a], pos[b]), ("vertex on edge", v, a, b)
    for (a, b), (c, d) in combinations(es, 2):
        common = {a, b} & {c, d}
        if common:
            (x,) = common
            o = ({a, b} - {x}).pop(), ({c, d} - {x}).pop()
            px, p0, p1 = pos[x], pos[o[0]], pos[o[1]]
            if orient(px, p0, p1) == 0:  # collinear: must point in opposite directions
                dot = (p0[0] - px[0]) * (p1[0] - px[0]) + (p0[1] - px[1]) * (p1[1] - px[1])
                assert dot < 0, ("overlapping adjacent edges", a, b, c, d)
        else:
            assert not seg_inter(pos[a], pos[b], pos[c], pos[d]), ("crossing", a, b, c, d)


def max_forest(verts, es, w):
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    E = [(idx[a], idx[b]) for a, b in es]
    best = 0
    for mask in range(1 << n):
        par = list(range(n))

        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        ok = True
        for a, b in E:
            if mask >> a & 1 and mask >> b & 1:
                ra, rb = f(a), f(b)
                if ra == rb:
                    ok = False
                    break
                par[ra] = rb
        if ok:
            best = max(best, sum(w[verts[i]] for i in range(n) if mask >> i & 1))
    return best


if __name__ == "__main__":
    for (k, j) in [(1, 0), (2, 0), (3, 0), (1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2), (2, 3), (4, 2)]:
        verts, es, pos, w, col = build(k, j)
        check_plane(verts, es, pos)
        assert all(col[a] != col[b] for a, b in es)
        assert sum(w.values()) == (2 * j + 3) * k ** (j + 1)
        n = len(verts)
        bound = (j + 2) * k ** (j + 1) + (j + 1) * k ** j
        msg = f"k={k} j={j} (D={j+1}) n={n} m={len(es)} plane+colour ok"
        if n <= 22:
            M = max_forest(verts, es, w)
            assert M <= bound, (M, bound)
            msg += f", max forest weight {M} <= bound {bound} (total {sum(w.values())})"
        print(msg)
