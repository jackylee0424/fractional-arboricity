"""Fast va_f evaluator (search lane; NOT a verifier).

va_f(G) = max_y y(V) / max_F y(F)  (F induced forests) = min fractional cover.
Column generation: LP over a pool of forests (HiGHS, floating point), pricing
by ILS heuristic (C++) and, when it fails, exact branch and bound (C++,
integer-scaled weights).  exact_value() re-solves the final LP exactly with
Fractions on the active set and certifies both bounds:
  lower: rational y with exact max_F y(F) (B&B over integers) -> y(V)/max
  upper: rational cover x on pool forests (exact coverage check) -> sum x
"""
import ctypes
import os
import random
from fractions import Fraction
from math import lcm

import numpy as np
from scipy.optimize import linprog

_here = os.path.dirname(os.path.abspath(__file__))
_lib = ctypes.CDLL(os.path.join(_here, "build", "vafcore.so"))
u64 = ctypes.c_ulonglong
_lib.exact_forest.restype = ctypes.c_longlong
_lib.exact_forest.argtypes = [ctypes.c_int, ctypes.POINTER(u64), ctypes.POINTER(ctypes.c_longlong),
                              ctypes.c_longlong, u64, ctypes.c_longlong, ctypes.POINTER(u64),
                              ctypes.POINTER(ctypes.c_longlong), ctypes.POINTER(ctypes.c_int)]
_lib.heur_forest.restype = ctypes.c_int
_lib.heur_forest.argtypes = [ctypes.c_int, ctypes.POINTER(u64), ctypes.POINTER(ctypes.c_double),
                             ctypes.c_double, ctypes.c_int, ctypes.c_uint, ctypes.c_int,
                             ctypes.POINTER(u64), ctypes.POINTER(ctypes.c_double)]
_lib.is_forest.restype = ctypes.c_int
_lib.is_forest.argtypes = [ctypes.c_int, ctypes.POINTER(u64), u64]


def masks(n, edges):
    a = (u64 * n)()
    for u, v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a


def bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def is_forest(n, adj, S):
    return bool(_lib.is_forest(n, adj, S))


def exact_max_forest(n, adj, wint, init_best=-1, init_S=0, nodelimit=0):
    """Exact max_F sum wint (nonnegative ints). Returns (value, mask, nodes)."""
    W = (ctypes.c_longlong * n)(*[int(x) for x in wint])
    outS = u64(); nodes = ctypes.c_longlong(); st = ctypes.c_int()
    val = _lib.exact_forest(n, adj, W, init_best, init_S, nodelimit,
                            ctypes.byref(outS), ctypes.byref(nodes), ctypes.byref(st))
    if st.value != 0:
        raise RuntimeError("node limit")
    return val, outS.value, nodes.value


def heur(n, adj, w, thresh, iters=400, seed=0, maxout=8):
    Wd = (ctypes.c_double * n)(*[float(x) for x in w])
    out = (u64 * maxout)(); ow = (ctypes.c_double * maxout)()
    k = _lib.heur_forest(n, adj, Wd, thresh, iters, seed, maxout, out, ow)
    if k == 0:
        return [], (out[0], ow[0])
    return [(out[i], ow[i]) for i in range(k)], (out[0], ow[0])


def max_forest_exact_frac(n, adj, yfrac):
    """Exact max_F y(F) for rational y. Returns (Fraction, mask)."""
    D = 1
    for q in yfrac:
        D = lcm(D, Fraction(q).denominator)
    wint = [int(Fraction(q) * D) for q in yfrac]
    if max(wint) * n >= 1 << 62:
        raise OverflowError("weights too large")
    _, (S0, _) = heur(n, adj, wint, 1e300, iters=600, seed=1)
    v0 = sum(wint[i] for i in bits(S0))
    val, S, _ = exact_max_forest(n, adj, wint, v0 - 1, S0)
    assert is_forest(n, adj, S) and sum(wint[i] for i in bits(S)) == val
    return Fraction(val, D), S


class VafResult:
    pass


def vaf(n, edges, tol=1e-9, max_iter=2000, seed=0, heur_iters=300, pool=None, exact_check=True):
    """Column generation. Returns VafResult with .value (float), .y, .x, .pool."""
    adj = masks(n, edges)
    rng = random.Random(seed)
    P = set(pool or [])
    # initial pool: heuristic forests for uniform and random weights
    for t in range(max(6, n // 3)):
        w = [1.0 + (rng.random() if t else 0) for _ in range(n)]
        _, (S, _) = heur(n, adj, w, 1e300, iters=50, seed=rng.randrange(1 << 30))
        P.add(S)
    cov = 0
    for S in P:
        cov |= S
    for v in range(n):
        if not cov >> v & 1:
            P.add(1 << v)
    P = list(P)
    it = 0
    nexact = 0
    while True:
        it += 1
        A = np.zeros((len(P), n))
        for i, S in enumerate(P):
            A[i, bits(S)] = 1.0
        res = linprog(-np.ones(n), A_ub=A, b_ub=np.ones(len(P)), bounds=(0, None), method="highs")
        y = res.x
        val = -res.fun
        new, (bS, bw) = heur(n, adj, y, 1 + tol, iters=heur_iters, seed=rng.randrange(1 << 30))
        if new:
            P.extend(S for S, _ in new)
            if it < max_iter:
                continue
        if not exact_check:
            break
        # exact pricing on integer-scaled weights
        scale = 10 ** 9
        wint = [max(0, int(round(yi * scale))) for yi in y]
        v0 = sum(wint[i] for i in bits(bS))
        bestv, S, nodes = exact_max_forest(n, adj, wint, max(v0, int(scale * (1 + 1e-7))), bS)
        nexact += 1
        if bestv > int(scale * (1 + 1e-7)) and S not in P:
            P.append(S)
            if it < max_iter:
                continue
        break
    r = VafResult()
    r.value = val
    r.y = y
    r.x = -res.ineqlin.marginals
    r.pool = P
    r.iters = it
    r.nexact = nexact
    r.n = n
    r.edges = edges
    r.adj = adj
    return r


# ---------------------------------------------------------------- exact finish
def _solve_exact(rows, rhs, ncols):
    """Gaussian elimination over Fractions; returns one solution (free vars 0)
    or None if inconsistent."""
    M = [list(map(Fraction, r)) + [Fraction(b)] for r, b in zip(rows, rhs)]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    for i in range(r, len(M)):
        if M[i][-1] != 0:
            return None, r
    sol = [Fraction(0)] * ncols
    for i, c in enumerate(piv):
        sol[c] = M[i][-1]
    return sol, r


def exact_value(r, eps=1e-7):
    """Exact certification for result r. Returns dict with lower (Fraction,
    from y and exact max forest), upper (Fraction, from x cover) and the
    rational y."""
    n, P, y, x = r.n, r.pool, r.y, r.x
    T = [S for S, xi in zip(P, x) if True]
    Ay = [sum(y[i] for i in bits(S)) for S in P]
    tight = [S for S, a in zip(P, Ay) if a > 1 - eps]
    Z = [v for v in range(n) if y[v] < eps]
    rows, rhs = [], []
    for S in tight:
        row = [0] * n
        for i in bits(S):
            row[i] = 1
        rows.append(row); rhs.append(1)
    for v in Z:
        row = [0] * n; row[v] = 1
        rows.append(row); rhs.append(0)
    yq, rank = _solve_exact(rows, rhs, n)
    out = {"rank": rank}
    if yq is None or rank < n:
        # fall back to rationalising floats
        yq = [Fraction(float(t)).limit_denominator(10 ** 6) if t > eps else Fraction(0) for t in y]
    if any(t < 0 for t in yq):
        yq = [max(t, Fraction(0)) for t in yq]
    mf, S = max_forest_exact_frac(n, r.adj, yq)
    out["y"] = yq
    out["max_forest"] = mf
    out["forest"] = bits(S)
    out["lower"] = sum(yq) / mf
    # upper: x on support columns, equations for vertices with y>0
    supp = [i for i, xi in enumerate(x) if xi > eps]
    pos = [v for v in range(n) if yq[v] > 0]
    rows = [[1 if (P[j] >> v & 1) else 0 for j in supp] for v in pos]
    xq, _ = _solve_exact(rows, [1] * len(pos), len(supp))
    if xq is not None and all(t >= 0 for t in xq):
        cover = [sum(xq[k] for k, j in enumerate(supp) if P[j] >> v & 1) for v in range(n)]
        if all(c >= 1 for c in cover):
            out["upper"] = sum(xq)
            out["x"] = {P[j]: xq[k] for k, j in enumerate(supp) if xq[k] != 0}
    if "upper" not in out:
        # fallback: rationalise the float cover, then scale to fix coverage
        xq = [Fraction(float(x[j])).limit_denominator(10 ** 7) for j in supp]
        cover = [sum(xq[k] for k, j in enumerate(supp) if P[j] >> v & 1) for v in range(n)]
        if all(c > 0 for c in cover):
            fac = max([1 / c for c in cover] + [Fraction(1)])
            out["upper"] = fac * sum(xq)
            out["x"] = {P[j]: fac * xq[k] for k, j in enumerate(supp) if xq[k] != 0}
    return out


def witness_json(n, edges, yq, note=""):
    import json
    D = 1
    for q in yq:
        D = lcm(D, q.denominator)
    return json.dumps({"claim": "bkkp-vaf-violation", "n": n, "edges": [list(e) for e in edges],
                       "weights": [f"{q.numerator}/{q.denominator}" for q in yq], "note": note})
