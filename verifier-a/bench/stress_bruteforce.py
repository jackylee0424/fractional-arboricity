"""Stress: verify_bytes (method both) against the brute force over all
subsets, on random graphs (planar triangle-free and arbitrary).

    python bench/stress_bruteforce.py [cases] [nmax] [seed]
"""
import os
import random
import sys
import time
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "controls"))
import bruteforce  # noqa: E402
import gen  # noqa: E402
import verify  # noqa: E402


def main():
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(seed)
    t = time.time()
    stats = {}
    for i in range(cases):
        n = rng.randrange(4, nmax + 1)
        r = rng.random()
        if r < 0.6:
            n, E = gen.random_planar_trianglefree(n, rng, keep=rng.choice([0.6, 0.8, 0.9, 1.0]))
        elif r < 0.75:
            n, E = gen.random_quadrangulation(n, rng)
        else:
            p = rng.choice([0.15, 0.3, 0.45])
            E = [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < p]
        w = gen.random_weights(n, rng, rng.choice(["mixed", "small", "uniform"]))
        v = verify.verify_bytes(gen.dumps(gen.witness(n, E, w)), method="both")
        total, best, ratio = bruteforce.ratio_of(n, E, w)
        ok = v["status"] in ("VIOLATED", "NOT_VIOLATED", "INVALID")
        if v["max_forest"] is not None:
            ok &= v["max_forest"] == bruteforce.fstr(best) and v["ratio"] == bruteforce.fstr(ratio)
        if v["status"] in ("VIOLATED", "NOT_VIOLATED"):
            ok &= v["status"] == ("VIOLATED" if ratio > Fraction(8, 5) else "NOT_VIOLATED")
        stats[v["status"]] = stats.get(v["status"], 0) + 1
        if not ok:
            print("MISMATCH", n, E, w, v, flush=True)
            sys.exit(1)
    print("cases", cases, "nmax", nmax, "seed", seed, "statuses", stats,
          "all agree with brute force; %.1fs" % (time.time() - t))


if __name__ == "__main__":
    main()
