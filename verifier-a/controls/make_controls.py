"""Write the control witnesses and expected.json.

Expected values come from closed forms (stated per control) and, wherever
n <= 20, from the independent brute force in bruteforce.py, which must agree
with the closed form.  verify.py is never consulted.

    python make_controls.py
"""

import json
import os
import random
from fractions import Fraction

from bruteforce import brute_max_forest, fstr

HERE = os.path.dirname(os.path.abspath(__file__))
CLAIM = "bkkp-vaf-violation"


def norm(E):
    return sorted(set((min(u, v), max(u, v)) for u, v in E))


def q3():
    return 8, norm((i, i ^ (1 << b)) for i in range(8) for b in range(3))


def dodecahedron():  # generalised Petersen graph GP(10, 2)
    E = []
    for i in range(10):
        E += [(i, (i + 1) % 10), (i, 10 + i), (10 + i, 10 + (i + 2) % 10)]
    return 20, norm(E)


def petersen():  # GP(5, 2)
    E = []
    for i in range(5):
        E += [(i, (i + 1) % 5), (i, 5 + i), (5 + i, 5 + (i + 2) % 5)]
    return 10, norm(E)


def complete(n):
    return n, norm((i, j) for i in range(n) for j in range(i + 1, n))


def k33():
    return 6, norm((i, 3 + j) for i in range(3) for j in range(3))


def cycle(n):
    return n, norm((i, (i + 1) % n) for i in range(n))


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


def subdivide(n, E):
    """Subdivide every edge once."""
    out = []
    k = n
    for u, v in E:
        out += [(u, k), (k, v)]
        k += 1
    return k, norm(out)


def disjoint(*graphs):
    n0 = 0
    E = []
    for n, Eg in graphs:
        E += [(u + n0, v + n0) for u, v in Eg]
        n0 += n
    return n0, norm(E)


def wit(n, E, weights=None, note=None):
    d = {"claim": CLAIM, "n": n, "edges": [list(e) for e in E],
         "weights": weights if weights is not None else ["1"] * n}
    if note:
        d["note"] = note
    return d


def main():
    rng = random.Random(20261205)
    controls = []  # (name, witness dict or raw text, expected dict, args)

    def add(name, w, expected, args=None, brute=True):
        exp = dict(expected)
        if brute and isinstance(w, dict) and w["n"] <= 20:
            best, _ = brute_max_forest(w["n"], [tuple(e) for e in w["edges"]], w["weights"])
            total = sum((Fraction(x) for x in w["weights"]), Fraction(0))
            bf = {"total": fstr(total), "max_forest": fstr(best), "ratio": fstr(total / best)}
            for k, v in bf.items():
                if k in exp and exp[k] != v:
                    raise SystemExit("closed form and brute force disagree on %s %s: %s vs %s"
                                     % (name, k, exp[k], v))
                exp[k] = v
            exp["source"] = exp.get("source", "") + "; brute force over all 2^%d subsets" % w["n"]
        controls.append((name, w, exp, args or []))

    # --- SPEC controls -------------------------------------------------------
    n, E = q3()
    add("q3_uniform", wit(n, E, note="cube, uniform"),
        {"status": "NOT_VIOLATED", "planar": True, "triangle_free": True,
         "total": "8", "max_forest": "5", "ratio": "8/5",
         "source": "closed form: va_f(Q3) = 8/5 (BKKP); max induced forest of Q3 has 5 vertices"})
    n, E = dodecahedron()
    add("dodecahedron_uniform", wit(n, E, note="dodecahedron, uniform"),
        {"status": "NOT_VIOLATED", "planar": True, "triangle_free": True,
         "total": "20", "max_forest": "14", "ratio": "10/7",
         "source": "closed form: va_f = 10/7 (SPEC); vertex-transitive so uniform weights optimal"})
    n, E = complete(4)
    add("k4_uniform", wit(n, E), {"status": "INVALID", "planar": True, "triangle_free": False,
                                  "total": "4", "max_forest": "2", "ratio": "2",
                                  "source": "closed form: any 3 vertices of K4 form a triangle"})
    n, E = k33()
    add("k33_uniform", wit(n, E), {"status": "INVALID", "planar": False, "triangle_free": True,
                                   "total": "6", "max_forest": "4", "ratio": "3/2",
                                   "source": "closed form: K3,3 non-planar (Kuratowski); max induced forest is a K1,3"})
    tn = 15
    tE = norm((i, rng.randrange(i)) for i in range(1, tn))
    tw = ["%d/%d" % (rng.randrange(0, 20), rng.randrange(1, 9)) for _ in range(tn)]
    tw[0] = "3/7"
    add("tree_random_weights", wit(tn, tE, tw, note="random tree, random weights"),
        {"status": "NOT_VIOLATED", "planar": True, "triangle_free": True, "ratio": "1",
         "source": "closed form: a forest is its own maximum forest"})
    n, E = cycle(5)
    add("c5_uniform", wit(n, E), {"status": "NOT_VIOLATED", "planar": True, "triangle_free": True,
                                  "total": "5", "max_forest": "4", "ratio": "5/4",
                                  "source": "closed form: delete one vertex of C5"})
    n, E = complete(5)
    add("k5_uniform_positive", wit(n, E, note="ratio 5/2 > 8/5 but not planar, has triangles"),
        {"status": "INVALID", "planar": False, "triangle_free": False,
         "total": "5", "max_forest": "2", "ratio": "5/2",
         "source": "closed form: any 3 vertices of K5 form a triangle"})
    n, E = q3()
    w = ["1"] * 8
    w[0] = "2"
    add("q3_planted_v0_2", wit(n, E, w, note="Q3 with y(0)=2"),
        {"status": "NOT_VIOLATED", "planar": True, "triangle_free": True,
         "source": "brute force"})
    w = ["1"] * 8
    w[5] = "7/3"
    add("q3_planted_v5_7over3", wit(n, E, w, note="Q3 with y(5)=7/3"),
        {"status": "NOT_VIOLATED", "planar": True, "triangle_free": True,
         "source": "brute force"})

    # --- extra controls ------------------------------------------------------
    n, E = q3()
    add("q3_uniform_2over3", wit(n, E, ["2/3"] * 8),
        {"status": "NOT_VIOLATED", "ratio": "8/5", "total": "16/3", "max_forest": "10/3",
         "source": "closed form: scaling invariance; ratio exactly at the threshold is not a violation"})
    add("q3_test_threshold_3_2", wit(n, E),
        {"status": "VIOLATED", "ratio": "8/5", "TEST_THRESHOLD_NOT_SPEC": True,
         "source": "closed form; test-only threshold 3/2 < 8/5 exercises the VIOLATED branch"},
        args=["--test-threshold", "3/2"])
    add("two_cubes", wit(*disjoint(q3(), q3())),
        {"status": "NOT_VIOLATED", "ratio": "8/5", "total": "16", "max_forest": "10",
         "source": "closed form: additivity over components"}, brute=False)
    n, E = disjoint(q3(), (2, [(0, 1)]))
    add("cube_plus_edge", wit(n, E), {"status": "NOT_VIOLATED", "ratio": "10/7",
                                      "source": "closed form: (8+2)/(5+2)"})
    n, E = disjoint(cycle(4), cycle(5), (1, []))
    add("c4_c5_isolated", wit(n, E, ["1", "2", "3", "4", "1/2", "1/3", "1/4", "1/5", "1/6", "5"]),
        {"status": "NOT_VIOLATED", "planar": True, "triangle_free": True,
         "source": "closed form: drop the lightest vertex of each cycle"})
    n, E = petersen()
    add("petersen_uniform", wit(n, E), {"status": "INVALID", "planar": False, "triangle_free": True,
                                        "total": "10", "max_forest": "7", "ratio": "10/7",
                                        "source": "closed form: Petersen is non-planar, decycling number 3"})
    n, E = subdivide(*complete(5))
    add("k5_subdivided", wit(n, E), {"status": "INVALID", "planar": False, "triangle_free": True,
                                     "source": "closed form: subdivision of K5 is non-planar"})
    n, E = subdivide(*k33())
    add("k33_subdivided", wit(n, E), {"status": "INVALID", "planar": False, "triangle_free": True,
                                      "source": "closed form: subdivision of K3,3 is non-planar"})
    n, E = grid(4, 4)
    add("grid4x4_uniform", wit(n, E), {"status": "NOT_VIOLATED", "planar": True, "triangle_free": True,
                                       "source": "brute force"})
    n, E = grid(4, 5)
    gw = [str(rng.randrange(0, 6)) for _ in range(n)]
    add("grid4x5_random", wit(n, E, gw), {"status": "NOT_VIOLATED", "planar": True,
                                          "triangle_free": True, "source": "brute force"})
    add("single_vertex", wit(1, [], ["5/3"]), {"status": "NOT_VIOLATED", "ratio": "1",
                                               "source": "closed form"})
    n, E = q3()
    w = ["0"] * 8
    w[0] = "1"
    add("q3_one_nonzero", wit(n, E, w), {"status": "NOT_VIOLATED", "ratio": "1",
                                         "source": "closed form"})

    # --- malformed / hypothesis-breaking inputs (all INVALID) ----------------
    n, E = cycle(4)
    bad = {
        "bad_float_weight": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": [0.5, "1", "1", "1"]}' % CLAIM,
        "bad_decimal_string": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": ["0.5", "1", "1", "1"]}' % CLAIM,
        "bad_negative_weight": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": ["-1", "1", "1", "1"]}' % CLAIM,
        "bad_zero_denominator": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": ["1/0", "1", "1", "1"]}' % CLAIM,
        "bad_all_zero": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": ["0", "0", "0", "0/5"]}' % CLAIM,
        "bad_duplicate_edge": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,0],[1,2],[2,3],[0,3]], "weights": ["1", "1", "1", "1"]}' % CLAIM,
        "bad_self_loop": '{"claim": "%s", "n": 4, "edges": [[0,0],[0,1],[1,2],[2,3],[0,3]], "weights": ["1", "1", "1", "1"]}' % CLAIM,
        "bad_edge_range": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,4]], "weights": ["1", "1", "1", "1"]}' % CLAIM,
        "bad_weight_count": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": ["1", "1", "1"]}' % CLAIM,
        "bad_unknown_key": '{"claim": "%s", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": ["1", "1", "1", "1"], "extra": 1}' % CLAIM,
        "bad_duplicate_key": '{"claim": "%s", "n": 4, "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": ["1", "1", "1", "1"]}' % CLAIM,
        "bad_claim": '{"claim": "something-else", "n": 4, "edges": [[0,1],[1,2],[2,3],[0,3]], "weights": ["1", "1", "1", "1"]}',
        "bad_n_bool": '{"claim": "%s", "n": true, "edges": [], "weights": ["1"]}' % CLAIM,
        "bad_not_json": '{"claim": ',
    }
    for name, text in bad.items():
        controls.append((name, text, {"status": "INVALID", "source": "malformed input"}, []))

    expected = {}
    for name, w, exp, args in controls:
        path = os.path.join(HERE, name + ".json")
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            if isinstance(w, dict):
                json.dump(w, fh)
            else:
                fh.write(w)
        exp = dict(exp)
        exp["source"] = exp.get("source", "").lstrip("; ")
        expected[name] = {"file": name + ".json", "args": args, "expected": exp}
    with open(os.path.join(HERE, "expected.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(expected, fh, indent=1)
    print("wrote %d controls" % len(expected))


if __name__ == "__main__":
    main()
