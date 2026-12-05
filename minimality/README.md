# Minimality: no counterexample with at most 11 vertices

**Claim.** Every triangle-free planar graph with n ≤ 11 vertices has va_f ≤ 8/5. So W12
(n = 12) is a counterexample of minimum order.

**Lean status:** not formalised. This claim rests on the Python checks below.

## Why a finite list suffices

Let G be a counterexample with the fewest vertices.

- **Minimum degree ≥ 2.** A vertex v of degree ≤ 1 can be added to every forest of a
  fractional cover of G − v, so va_f(G) = max(va_f(G − v), 1). Since va_f(G) > 8/5 > 1,
  G − v would be a smaller counterexample.
- **Edge-maximal.** Adding edges never lowers va_f: an induced forest of the bigger graph is
  an induced forest of G. So we may add edges while the graph stays triangle-free and planar,
  until no more can be added. Minimum degree stays ≥ 2.
- **Connected.** An edge-maximal triangle-free planar graph is connected: an edge between two
  components keeps it triangle-free and planar.

So it suffices to check every connected, edge-maximal triangle-free planar graph with minimum
degree ≥ 2 on n ≤ 11 vertices.

## The certificates

`results/mincert-<n>.jsonl` (n = 2 … 11) has one record per such graph, up to isomorphism
(1,953 graphs at n = 11; 2,434 in total). Each record gives the edge list and an exact
fractional cover: induced forests F with rationals x_F ≥ 0, covering every vertex with total
weight ≥ 1 and with Σ x_F ≤ 8/5. A cover is a proof that va_f ≤ Σ x_F ≤ 8/5.
`results/mincert.log` is the generator's summary.

| n | connected triangle-free planar graphs | edge-maximal, min degree ≥ 2 | max Σ x_F |
|---|---|---|---|
| 4 | 3 | 1 | 4/3 |
| 5 | 6 | 2 | 7/5 |
| 6 | 18 | 3 | 3/2 |
| 7 | 55 | 7 | 3/2 |
| 8 | 230 | 23 | 8/5 |
| 9 | 1,063 | 79 | 8/5 |
| 10 | 6,161 | 366 | 8/5 |
| 11 | 41,004 | 1,953 | 8/5 |

## Re-checking (needs Python 3 and networkx)

```sh
cd minimality
python check_mincert.py 2 3 4 5 6 7 8 9 10 11   # ~15 s
python check_enum.py 11                         # ~3 min
```

- `check_mincert.py` is independent of the generator. For every record it checks that the
  graph is simple, planar (networkx), triangle-free, has minimum degree ≥ 2 and is
  edge-maximal (no non-edge can be added without a triangle or losing planarity). It checks
  that the records are pairwise non-isomorphic, and that every cover set induces a forest
  (union-find), covers every vertex ≥ 1, and has Σ x_F ≤ 8/5. All in exact `Fraction`s.
- `check_enum.py` re-runs the enumeration in `tfenum_lib.py` and checks that the records are
  exactly its output, up to isomorphism.

## Caveat: completeness of the enumeration

The certificates prove va_f ≤ 8/5 for every graph *in the list*. That the list contains
*every* connected edge-maximal triangle-free planar graph with minimum degree ≥ 2 rests on
one implementation, `tfenum_lib.py`:

- It builds connected triangle-free planar graphs on n vertices from those on n − 1 vertices
  by adding a vertex joined to a nonempty independent set. This is complete, since every
  connected graph has a vertex whose removal leaves it connected, and both properties are
  hereditary.
- Isomorphic copies are removed with degree-sequence and Weisfeiler–Lehman hash buckets,
  then an exact VF2 isomorphism test (networkx).
- Its counts of connected triangle-free planar graphs match the known values for n ≤ 6. For
  7 ≤ n ≤ 11 they have not been compared with a second, independent enumeration.

## Generator (untrusted)

`mincert.py` produced the certificates. It uses the same enumeration plus a floating-point
LP column-generation solver (`vafx.py`, with the C++ helper `vafcore.cpp`), whose output is
rationalised. It needs networkx, numpy, scipy and a compiled helper:

```sh
mkdir -p build && g++ -O3 -march=native -shared -fPIC -o build/vafcore.so vafcore.cpp
python mincert.py 11
```

Nothing it computes is trusted: `check_mincert.py` re-checks every certificate exactly.
