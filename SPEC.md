# SPEC: fractional vertex arboricity of triangle-free planar graphs (BKKP Conj. 1.2)

> This is the specification both verifiers in this repository were written
> against, copied from the working repository. Only references to internal
> files were removed. Witness files in `witnesses/` follow the format below.

Frozen 2026-12-05 by the lead (Claude Opus 5.5), before any search.
Change only through the Amendments section at the end.

## Statement (frozen)

**Source:** Bonamy, Kardoš, Kelly, Postle, arXiv:2009.12189, Conjecture 1.2.
The exact wording was re-read from the paper before announcement
(amendment 1).

**Conjecture:** every triangle-free planar graph G satisfies
va_f(G) ≤ 8/5.

**Definitions.**
- A vertex set F ⊆ V(G) is **acyclic** if G[F] is a forest.
- **va_f(G)** is the optimum of the LP
  min Σ_F x_F subject to Σ_{F ∋ v} x_F ≥ 1 for every v, and x ≥ 0,
  where F ranges over acyclic sets.
- **By LP duality:**
  va_f(G) = max over weights y ≥ 0 (y ≠ 0) of y(V) / max_{F acyclic} y(F).

**Target.** A counterexample is a simple, planar, triangle-free graph G
with weights y such that y(V) / max_F y(F) > 8/5.

**Known values (oracles and controls; recompute exactly):**
- Q₃ (the cube) has va_f = 8/5 exactly, so the conjecture is tight;
- the dodecahedron has va_f = 10/7;
- forests have va_f = 1.

## Witness format (JSON)

```json
{
  "claim": "bkkp-vaf-violation",
  "n": 24,
  "edges": [[0, 1], [1, 2], ...],
  "weights": ["p/q", ...],
  "note": "optional"
}
```

- Vertices are 0..n−1. The edges must form a simple graph.
- The n weights are nonnegative rationals given as strings.

## Verdict (one JSON object on stdout)

- `status`: VIOLATED | NOT_VIOLATED | INVALID | ERROR.
- `n`, `m`, `planar` (bool), `triangle_free` (bool).
- `total` = y(V); `max_forest` = max_F y(F); `ratio` = total / max_forest.
  All exact rationals as strings.
- `forest_attaining_max`: a vertex list, which must induce a forest.
- `witness_sha256`.
- **VIOLATED iff** the graph is planar, triangle-free and simple, and
  ratio > 8/5.

## Exact requirements

- **Planarity:** an exact combinatorial test. A Kuratowski or embedding
  certificate is preferred, and the embedding should be checked with
  Euler's formula.
- **Triangle-free:** direct check.
- **max_F y(F):** exact over integers, after scaling the weights by their
  common denominator. It must be a complete algorithm, such as branch and
  bound, DP, or MaxSAT with an independent exact re-check of optimality.
  - The verifier outputs a maximising forest (checked acyclic).
  - It must prove that no acyclic set exceeds that weight. A solver's
    "optimal" status alone does not count; it needs a certificate or a
    complete search.
- **Size:** verifiers must handle n ≤ 60.

## Controls

- **Q₃ with uniform weights:** ratio exactly 8/5, NOT_VIOLATED.
- **The dodecahedron with uniform weights:** ratio 10/7.
- **K₄:** INVALID (not triangle-free).
- **K₃,₃:** INVALID (not planar).
- **A tree:** ratio 1.
- **C₅ with uniform weights:** ratio 5/4.
- **A positive control:** a non-planar or triangle-containing graph with a
  ratio above 8/5 (for example K₅ uniform: 5/2). It must be INVALID, not
  VIOLATED.
- **A planted test:** the same Q₃ witness with one weight perturbed; the
  ratio is computed exactly against an independent brute force over all
  2^8 subsets.

## Certification

Two verifiers written blind to each other (different model families) must
both return VIOLATED with the same exact ratio. Lean status must be
reported.

## Amendments
- **2026-12-05 (lead), amendment 1: source wording confirmed; the
  criterion is justified (the statement is unchanged).**
  - **Source:** arXiv:2009.12189 v1 (25 Sep 2020), Conjecture 1.2:
    "Every triangle-free planar graph has fractional vertex-arboricity at
    most 8/5."
  - **BKKP's definition** is measure-theoretic. va_f(G) is the infimum of
    k such that each vertex v gets a measurable ϕ(v) ⊆ (0, k) of measure 1,
    and for each α the set {v : α ∈ ϕ(v)} induces a forest.
  - **Why the weights criterion is sufficient.** Let y ≥ 0 be weights and
    M = max over acyclic sets F of y(F). For any such ϕ,
    y(V) = Σ_v y_v·|ϕ(v)| = ∫₀ᵏ y({v : α ∈ ϕ(v)}) dα ≤ k·M.
    So every feasible k satisfies k ≥ y(V)/M, and va_f(G) ≥ y(V)/M.
    Hence ratio > 8/5 implies va_f(G) > 8/5. No LP-equivalence theorem is
    needed.
