"""Timing of verify.verify_bytes (default method 'auto') on random
quadrangulations and on fat box-surface quadrangulations.

    python bench/bench.py [reps]
"""
import os
import random
import statistics
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import gen  # noqa: E402
import verify  # noqa: E402


def one(n, E, w, method="auto"):
    t = time.time()
    v = verify.verify_bytes(gen.dumps(gen.witness(n, E, w)), method=method)
    dt = time.time() - t
    assert v["status"] == "NOT_VIOLATED", (v["status"], v["reasons"])
    return dt, v


def main():
    reps = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    rng = random.Random(20261205)
    print("| family | n | weights | reps | width min-max | median s | max s | DP max s | BB max s (completed) | BB cross-checks completed |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    fams = [("random quadrangulation", lambda n: gen.random_quadrangulation(n, rng)),
            ("random quadrangulation, min deg 3",
             lambda n: gen.random_quadrangulation_mindeg3(
                 {30: (1, 2, 4), 40: (1, 3, 4), 60: (1, 4, 5)}[n], rng, 1000))]
    for fname, mk in fams:
        for n in (30, 40, 60):
            for wk in ("uniform", "mixed"):
                ts, ws, algs, dpt, bbt, bbok = [], [], set(), [0], [0], 0
                for _ in range(reps):
                    nn, E = mk(n)
                    w = gen.random_weights(nn, rng, wk)
                    dt, v = one(nn, E, w)
                    ts.append(dt)
                    c = v["certificates"]["max_forest"]
                    ws.append(c["td_width"])
                    algs.add("+".join(c["algorithms"]))
                    dpt.append(verify.LAST_TIMINGS.get("dp", 0))
                    bbt.append(verify.LAST_TIMINGS.get("bb", 0))
                    bbok += "bb" in c["algorithms"]
                print("| %s | %d | %s | %d | %d-%d | %.2f | %.2f | %.2f | %.2f | %d/%d |" % (
                    fname, nn, wk, reps, min(ws), max(ws), statistics.median(ts), max(ts),
                    max(dpt), max(bbt), bbok, reps), flush=True)
    for base in ((2, 2, 5), (2, 3, 4), (1, 4, 5), (3, 3, 3)):
        nn, E = gen.box_surface(*base)
        for wk in ("uniform", "mixed"):
            w = gen.random_weights(nn, rng, wk)
            dt, v = one(nn, E, w)
            c = v["certificates"]["max_forest"]
            print("| box surface %s | %d | %s | 1 | %d | %.2f | %.2f | %.2f | %.2f | %s |" % (
                "x".join(map(str, base)), nn, wk, c["td_width"], dt, dt,
                verify.LAST_TIMINGS.get("dp", 0), verify.LAST_TIMINGS.get("bb", 0),
                "+".join(c["algorithms"])), flush=True)


if __name__ == "__main__":
    main()
