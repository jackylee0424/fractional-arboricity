"""Seeded edge-deleted rectangular grids. Time the in-process verifier."""
import json
from random import Random
from statistics import median
from time import perf_counter_ns

from verify import verify


def sample(n, columns):
    rng = Random(20261205 + n)
    edges = []
    for v in range(n):
        if v % columns:
            edges.append([v-1, v])
        if v >= columns and (v % columns == 0 or rng.randrange(6)):
            edges.append([v-columns, v])
    permutation = list(range(n))
    rng.shuffle(permutation)
    return json.dumps(dict(claim="bkkp-vaf-violation", n=n,
        edges=[[permutation[u], permutation[v]] for u, v in edges],
        weights=[str(rng.randrange(1, 10)) for _ in range(n)])).encode()


if __name__ == "__main__":
    for n, columns in [(30, 5), (40, 5), (60, 6)]:
        raw = sample(n, columns)
        samples = []
        for _ in range(7):
            start = perf_counter_ns()
            verdict = verify(raw)
            samples.append(perf_counter_ns() - start)
        elapsed = median(samples)
        assert verdict["planar"] and verdict["triangle_free"]
        print(n, verdict["m"], verdict["ratio"], elapsed, "ns")
