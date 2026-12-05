"""pytest suite for verifier A.  Run from verifier-a/:  python -m pytest -q tests

Expected values come from closed forms or from the independent brute force
in controls/bruteforce.py, never from verify.py itself.
"""

import itertools
import json
import os
import random
import sys
from fractions import Fraction

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "controls"))

import bruteforce  # noqa: E402
import gen  # noqa: E402
import verify  # noqa: E402
import run_controls  # noqa: E402


def run(n, E, weights=None, **kw):
    return verify.verify_bytes(gen.dumps(gen.witness(n, E, weights)), **kw)


# --------------------------------------------------------------------------
# Controls
# --------------------------------------------------------------------------

def test_controls():
    ok, rows = run_controls.run_all(verbose=False)
    assert ok, [r for r in rows if r[5] != "PASS"]


# --------------------------------------------------------------------------
# Max forest: cross-check against brute force over all subsets (n <= 20)
# --------------------------------------------------------------------------

def _random_case(rng, nmax):
    n = rng.randrange(3, nmax + 1)
    r = rng.random()
    if r < 0.5 and n >= 4:
        n, E = gen.random_planar_trianglefree(n, rng, keep=rng.choice([0.5, 0.75, 0.9, 1.0]))
    elif r < 0.7:
        n, E = gen.random_tree(n, rng)
        E = gen.norm(E + [(rng.randrange(n), rng.randrange(n)) for _ in range(3)])
        E = [e for e in E if e[0] != e[1]]
    else:
        p = rng.choice([0.2, 0.35, 0.5])
        E = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
    w = gen.random_weights(n, rng, rng.choice(["mixed", "small", "uniform"]))
    return n, E, w


@pytest.mark.parametrize("seed", range(6))
def test_max_forest_vs_bruteforce_small(seed):
    rng = random.Random(1000 + seed)
    for _ in range(40):
        n, E, w = _random_case(rng, 14)
        best, _ = bruteforce.brute_max_forest(n, E, w)
        adj = verify._adj_from_edges(n, E)
        L, W = verify.scale_weights([Fraction(x) for x in w])
        dp, F, _ = verify.max_forest_dp(n, adj, W)
        bb, Fb, _ = verify.max_forest_bb(n, adj, W)
        assert Fraction(dp, L) == best, (n, E, w)
        assert Fraction(bb, L) == best, (n, E, w)
        for S in (F, Fb):
            mask = sum(1 << v for v in S)
            assert bruteforce.is_acyclic(mask, n, E)


@pytest.mark.parametrize("seed", range(3))
def test_full_verdict_vs_bruteforce_n18_20(seed):
    rng = random.Random(2000 + seed)
    n = 18 + seed
    n, E = gen.random_planar_trianglefree(n, rng, keep=0.9)
    w = gen.random_weights(n, rng, "mixed")
    v = run(n, E, w, method="both")
    total, best, ratio = bruteforce.ratio_of(n, E, w)
    assert v["status"] == "NOT_VIOLATED" or v["status"] == "VIOLATED"
    assert v["planar"] is True and v["triangle_free"] is True
    assert v["max_forest"] == bruteforce.fstr(best)
    assert v["ratio"] == bruteforce.fstr(ratio)
    assert v["status"] == ("VIOLATED" if ratio > Fraction(8, 5) else "NOT_VIOLATED")


def test_dodecahedron_and_cube_bruteforce():
    for (n, E), r in ((gen.cube(), "8/5"), (gen.dodecahedron(), "10/7")):
        v = run(n, E, method="both")
        assert v["ratio"] == r
        assert v["ratio"] == bruteforce.fstr(bruteforce.ratio_of(n, E, ["1"] * n)[2])


@pytest.mark.parametrize("n", [30, 40, 60])
def test_dp_vs_bb_on_quadrangulations(n):
    rng = random.Random(n)
    for kind in ("uniform", "mixed"):
        n_, E = gen.random_quadrangulation(n, rng)
        w = gen.random_weights(n, rng, kind)
        v = run(n, E, w, method="both")
        assert v["status"] == "NOT_VIOLATED", v["reasons"]
        mf = v["certificates"]["max_forest"]
        assert mf["dp_value"] == mf["bb_value"]


def test_hypercube_q4_not_planar():
    n, E = gen.hypercube(4)
    v = run(n, E)
    assert v["planar"] is False and v["status"] == "INVALID"


# --------------------------------------------------------------------------
# Planarity
# --------------------------------------------------------------------------

def _random_maximal_planar(n, rng):
    """Random triangulation by inserting vertices into faces (planar)."""
    faces = [(0, 1, 2), (0, 2, 1)]
    E = {(0, 1), (1, 2), (0, 2)}
    for x in range(3, n):
        a, b, c = faces.pop(rng.randrange(len(faces)))
        faces += [(a, b, x), (b, c, x), (c, a, x)]
        E |= {(a, x), (b, x), (c, x)}
    return n, gen.norm(E)


def test_planar_families():
    rng = random.Random(5)
    graphs = [gen.cube(), gen.dodecahedron(), gen.grid(6, 7), gen.cycle(9),
              gen.complete(4), gen.complete_bipartite(2, 7), gen.box_surface(2, 2, 3)]
    for n in (5, 12, 30, 60):
        graphs.append(_random_maximal_planar(n, rng))
        graphs.append(gen.random_quadrangulation(max(n, 4), rng))
    for n, E in graphs:
        adj = verify._adj_from_edges(n, E)
        planar, cert = verify.planarity(n, adj)
        assert planar and cert["type"] == "embedding"
        # independent re-check of the rotation system
        verify.check_rotation_system(n, adj, dict(enumerate(cert["rotation"])))


def test_nonplanar_families():
    rng = random.Random(6)
    graphs = [(gen.complete(5), "K5"), (gen.complete_bipartite(3, 3), "K3,3"),
              (gen.petersen(), "K3,3"), (gen.complete(6), None), (gen.hypercube(4), None),
              (gen.complete_bipartite(3, 4), "K3,3")]
    for n in (8, 20, 40):
        nn, E = _random_maximal_planar(n, rng)
        es = set(E)
        while True:
            u, v = rng.sample(range(nn), 2)
            if (min(u, v), max(u, v)) not in es:
                break
        graphs.append(((nn, gen.norm(E + [(u, v)])), None))  # m = 3n-5 > 3n-6
    for (n, E), kind in graphs:
        adj = verify._adj_from_edges(n, E)
        planar, cert = verify.planarity(n, adj)
        assert not planar and cert["type"] == "kuratowski"
        if kind:
            assert cert["kind"] == kind
        sub = [tuple(e) for e in cert["edges"]]
        assert set(sub) <= set(E)
        assert verify.check_kuratowski(n, sub)[0] == cert["kind"]


def test_planarity_random_sparse_graphs_certified():
    """Every outcome on random sparse graphs must carry a valid certificate
    (Euler-checked embedding or K5/K3,3 subdivision)."""
    rng = random.Random(7)
    seen = {True: 0, False: 0}
    for _ in range(120):
        n = rng.randrange(5, 16)
        m = rng.randrange(n, 3 * n - 5)
        allp = [(i, j) for i in range(n) for j in range(i + 1, n)]
        E = rng.sample(allp, min(m, len(allp)))
        adj = verify._adj_from_edges(n, E)
        planar, cert = verify.planarity(n, adj)
        seen[planar] += 1
        if planar:
            verify.check_rotation_system(n, adj, dict(enumerate(cert["rotation"])))
        else:
            verify.check_kuratowski(n, [tuple(e) for e in cert["edges"]])
    assert seen[True] > 5 and seen[False] > 5


def test_kuratowski_checker_rejects_non_subdivisions():
    for n, E in (gen.cube(), gen.cycle(6), gen.complete(4), gen.grid(3, 3)):
        with pytest.raises(verify.VerifierError):
            verify.check_kuratowski(n, E)
    n, E = gen.complete(5)
    with pytest.raises(verify.VerifierError):
        verify.check_kuratowski(n, E[:-1])  # K5 minus an edge is planar


def test_rotation_checker_rejects_bad_embedding():
    n, E = gen.cube()
    adj = verify._adj_from_edges(n, E)
    rot = {v: sorted(adj[v]) for v in range(n)}  # arbitrary rotation
    bad = False
    try:
        verify.check_rotation_system(n, adj, rot)
    except verify.VerifierError:
        bad = True
    # sorted rotations of Q3 give genus > 0; if not, perturb until they do
    if not bad:
        rot[0] = rot[0][::-1]
        with pytest.raises(verify.VerifierError):
            verify.check_rotation_system(n, adj, rot)


# --------------------------------------------------------------------------
# Triangle-free, simplicity, parsing
# --------------------------------------------------------------------------

def test_triangle_detection_vs_triples():
    rng = random.Random(8)
    for _ in range(200):
        n = rng.randrange(3, 12)
        E = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.3]
        es = set(E)
        has = any((a, b) in es and (b, c) in es and (a, c) in es
                  for a, b, c in itertools.combinations(range(n), 3))
        adj = verify._adj_from_edges(n, E)
        tri = verify.find_triangle(n, adj)
        assert (tri is not None) == has
        if tri:
            a, b, c = sorted(tri)
            assert (a, b) in es and (b, c) in es and (a, c) in es


def test_forest_checker():
    n, E = gen.cycle(6)
    adj = verify._adj_from_edges(n, E)
    assert not verify.induces_forest(adj, list(range(6)))
    assert verify.induces_forest(adj, [0, 1, 2, 3, 4])
    assert verify.induces_forest(adj, [])


@pytest.mark.parametrize("s,ok", [("1", True), ("0", True), ("3/4", True), ("10/5", True),
                                  ("-1", False), ("1/0", False), ("01", False), ("1.5", False),
                                  (" 1", False), ("1/", False), ("+1", False), ("1e3", False),
                                  (1, False), (None, False), ("1/-2", False), ("", False)])
def test_parse_rational(s, ok):
    if ok:
        assert verify.parse_rational(s) == Fraction(s)
    else:
        with pytest.raises(verify.InvalidWitness):
            verify.parse_rational(s)


def test_threshold_strictness_and_scaling():
    n, E = gen.cube()
    for w in (["1"] * 8, ["7/3"] * 8, ["1000000000000000000000"] * 8):
        v = run(n, E, w)
        assert v["ratio"] == "8/5" and v["status"] == "NOT_VIOLATED" and v["margin"] == "0"


def test_test_threshold_marks_verdict():
    n, E = gen.cube()
    v = run(n, E, threshold=Fraction(3, 2))
    assert v["status"] == "VIOLATED" and v["TEST_THRESHOLD_NOT_SPEC"] is True
    v = run(n, E)
    assert "TEST_THRESHOLD_NOT_SPEC" not in v


def test_sha256_and_determinism():
    n, E = gen.dodecahedron()
    raw = gen.dumps(gen.witness(n, E))
    v1 = verify.verify_bytes(raw)
    v2 = verify.verify_bytes(raw)
    assert v1 == v2
    import hashlib
    assert v1["witness_sha256"] == hashlib.sha256(raw).hexdigest()


def test_forest_attaining_max_is_forest_with_claimed_weight():
    rng = random.Random(9)
    for _ in range(10):
        n, E = gen.random_quadrangulation(rng.randrange(8, 30), rng)
        w = gen.random_weights(n, rng)
        v = run(n, E, w)
        F = v["forest_attaining_max"]
        assert bruteforce.is_acyclic(sum(1 << x for x in F), n, E)
        assert sum((Fraction(w[x]) for x in F), Fraction(0)) == Fraction(v["max_forest"])


def test_would_be_violation_rechecked_by_both(monkeypatch):
    """With the DP disabled in 'auto', a (test-threshold) violation must
    still be confirmed by both algorithms run to completion."""
    monkeypatch.setattr(verify, "DP_AUTO_WIDTH", -1)
    n, E = gen.dodecahedron()
    v = run(n, E, threshold=Fraction(4, 3))
    mf = v["certificates"]["max_forest"]
    assert v["status"] == "VIOLATED" and v["ratio"] == "10/7"
    assert mf["algorithms"] == ["dp", "bb"] and mf["dp_value"] == mf["bb_value"] == 14
    v = run(n, E)
    assert v["status"] == "NOT_VIOLATED"
    assert v["certificates"]["max_forest"]["algorithms"] == ["bb"]
