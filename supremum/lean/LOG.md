# LOG: Lean proof that sup va_f = 2 over bipartite planar graphs

Agent: Claude Opus 5.5 (sub-agent of the lead), 2026-12-05. Lean 4.29.1, Mathlib v4.29.1
(same toolchain and manifest as `../../lean/`). `Statement.lean` and `Duality.lean` are verbatim
copies of `../../lean/Bkkp/` (only the import path changed); nothing in `../../lean/` was touched.
Built on Linux (WSL), in a scratch copy outside the repository, with the Mathlib packages
shared with the `../../lean/` build (no network, no Mathlib rebuild); at most 8 threads.

Public copy: the Python checks, originally in a `gen/` subdirectory, are in the parent
directory `supremum/`; the machine-specific build script was dropped; source comments point
to `supremum/PROOF.md` and `supremum/REVIEW.md` instead of internal working files.

## Design decisions

- **Vertex types by recursion, not `Fin n`.** `Gd k 0 = Fin k`,
  `Gd k (j+1) = Fin k × (Bool ⊕ Gd k j)`, `TV k j = Bool ⊕ Gd k j` (gadget plus terminals).
  So `Gd k (j+1) = Fin k × TV k j`: block `i` *is* a copy of the smaller graph with its
  terminals being the block's pair. The adjacency `tadj` is defined by the same recursion. This
  makes the (A)/(C) induction and the recursive drawing structural inductions on `j`, with the
  block restriction an induced-subgraph embedding. `G(D,k) = tgraph k (D-1)` (`famGraph D k`).
  Fintype / DecidableEq / decidable adjacency are computable instances.
- **Integer weights.** A vertex at depth `h` gets `k^(D-h)` (PROOF.md's weights times
  `(2D+1) k^D`, the referee's scaling). Recursively the weights of block `i` of `T_{j+1}` are the
  weights of its copy of `TV k j` (`wG_succ`), so the induction is in `ℕ`.
- **Error terms.** The induction proves (A) `≤ (j+1)k^(j+1) + j k^j` and (C)
  `≤ j k^(j+1) + (j+1) k^j` (gadget of height `j`, mass `(2j+1)k^(j+1)`). Normalised, the error
  is `j/((2j+1)k)` resp. `(j+1)/((2j+1)k)`, below PROOF.md's `ε_j = (j+1)/k`. Final:
  max acyclic weight `≤ (D+1)k^D + D k^(D-1)`, total `(2D+1) k^D`, so
  `va_f ≥ (2D+1)k/((D+1)k + D)`, which is `≥ 1/((D+1)/(2D+1) + D/k)` (`sup_bound_le`).
- Sanity check before formalising: `../check_family.py` builds the same graph, weights,
  colouring and drawing exactly (Fractions) and brute-forces the max forest weight for small
  cases: (D,k) = (2,2): 14/20 = 7/10, (2,3): 30/45, (3,2): 38/56 = 19/28 — equal to the
  referee's independent values (table in `../REVIEW.md`) and below the proved bound.

## Milestones

### M1 (done): weight bound, duality, bipartite

`SupBkkp/Family.lean` (graph, colouring, weights, `sum_wT`), `SupBkkp/Weight.lean`
(`gadget_bound` = claims (A) and (C) by induction, `top_unique` = the 4-cycle key fact,
`acyclic_blk` = blocks are induced copies, `acyclic_weight_le`, `famGraph_lower`,
`famGraph_lower_BKKP`). All built on the first or second attempt; build of each file < 5 s.

```
'Bkkp.Sup.tgraph_colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.acyclic_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.famGraph_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.famGraph_lower_BKKP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### M2 (done): upper bound and supremum

`SupBkkp/Upper.lean`: `fracVertexArboricity_le_two` (colour classes, LP form) and
`fracVertexArboricityBKKP_le_two` (`[0,1]` / `[1,2]`, measure form; the case where the feasible
set is not bounded below, i.e. `V` empty, uses `sInf = 0`). `SupBkkp/Supremum.lean`:
`exists_famGraph_gt` (take `k = D > 3/ε`: `va_f(G(D,D)) ≥ (2D+1)/(D+2) = 2 - 3/(D+2)`),
`isLUB_bipartiteValues`, `sSup_bipartiteValues` and the measure-form versions.

```
'Bkkp.Sup.fracVertexArboricity_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.fracVertexArboricityBKKP_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.exists_famGraph_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.isLUB_bipartiteValues' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.isLUB_bipartiteValuesBKKP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.sSup_bipartiteValues' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.sSup_bipartiteValuesBKKP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### M3 (done): planarity of every G(D,k) — the stretch goal (b)

- **Why not 3(a) first.** With the proved bound `(2D+1)k/((D+1)k+D)`, the smallest member above
  1.7 is `G(3,26)` with 18,982 vertices, and above 8/5 it is `G(2,17)` with 325 vertices
  (exhaustive search over `D ≤ 11, k < 400`). A W12-style kernel check (all edge pairs) is out of
  reach for the first and pointless once the general proof exists. So the general drawing was
  formalised directly; both instances are corollaries (`famGraph_3_26`, `famGraph_2_17`).
- **Drawing.** Terminals at `(∓1, 0)`; block `i` is the image of the drawing of `TV k j` under
  `Φ k i (u,v) = (v/(8k), (4i+2-2k+u)/(4k))` (closed unit diamond ↦ thin disjoint diamonds around
  segments of the y-axis); `T_0` singles at `Φ k i (0,0)`. Checked first in exact rationals by
  `../check_family.py` (11 pairs (D,k), up to 106 vertices / 208 edges; collinear opposite fan
  edges at a single, as in `G(1,1)`, are allowed since they meet only at the common endpoint).
- **Proof** (`SupBkkp/Drawing.lean`): invariant `Good k j` = `IsPlaneDrawing (tgraph k j)
  (posT k j)` and gadget vertices in the open diamond. Generic reduction
  `isPlaneDrawing_of_oriented` (check only oriented edge pairs), fan lemmas `E1_U`, `E1_x0`,
  `E1_term`, `E1E1`, block lemmas `Φ_block_eq` (disjoint diamonds), `Φ_mem_U`, `Φ_injective`,
  `Φ_seg_preimage`, and the corner lemma `E1_diamond`.
- **Pitfall hit and fixed.** `Sum.inr ((i, t) : Fin k × TV k j)` elaborated without an expected
  type (e.g. on one side of `=`) gets the implicit type `Fin k × TV k j` instead of
  `Gd k (j+1)`; the two are defeq only by unfolding `Gd`, so simp/rw (reducible transparency)
  failed to match. Fix: the abbrev `bv i t : TV k (j+1)` (moved to `Family.lean`) used everywhere.
- Drawing.lean: 594 lines, 7 s to elaborate.

```
'Bkkp.Sup.famGraph_planar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.famGraph_3_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.famGraph_2_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.card_TV' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Main theorems (done)

`SupBkkp/Main.lean`: `famGraph_spec`, `exists_bipartite_planar_gt`,
`isLUB_bipartitePlanarValues`, `sSup_bipartitePlanarValues` (+ `BKKP` measure-form versions),
`no_bound_below_two`, `bkkp_conjecture_false` (`¬ BKKPConjecture ∧ ¬ BKKPConjectureBKKP`, using
the definitions copied from `../../lean/`).

```
'Bkkp.Sup.famGraph_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.exists_bipartite_planar_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.isLUB_bipartitePlanarValues' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.isLUB_bipartitePlanarValuesBKKP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.sSup_bipartitePlanarValues' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.sSup_bipartitePlanarValuesBKKP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.no_bound_below_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.Sup.bkkp_conjecture_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Faithfulness checks of the family definition

- `SupBkkp/Sanity.lean`: `card_TV` (general vertex count `2 + 2Σ_{h=1}^{D-1} k^h + k^D`) and
  `decide +kernel` vertex/edge counts for (D,k) = (2,2), (2,3), (3,2): 10/16, 17/30, 22/40, equal to
  the table in `../REVIEW.md`.
- `../compare_referee.py` (networkx): the Python mirror of the Lean definition is
  weighted-isomorphic to the referee's construction (`../referee_check.py`) for
  (D,k) ∈ {(1,1), (1,3), (2,1), (2,2), (2,3), (3,2), (3,3), (4,2), (2,5)} (up to 53 vertices).
  All True.
- `../check_family.py`: brute-force max forest weight equals the referee's exact values
  (7/10, 2/3, 19/28) and is below the proved bound.

### Audit and build

- `grep` for `sorry|native_decide|ofReduceBool|^axiom|admit|implemented_by|extern` in `SupBkkp/`:
  no hits. `Statement.lean`, `Duality.lean` identical to `../../lean/Bkkp/` apart from the import
  line (`diff`).
- Clean build (`rm -rf .lake/build` in the work dir, Mathlib cached), 8 threads:
  **38.5 s wall, 55.5 s user CPU, peak RSS 6.4 GB**; no warnings. Per file: Statement 2.0 s,
  Duality 3.7, Family 3.9, Upper 3.0, Sanity 4.1, Weight 5.8, Drawing 7.0, Supremum 3.4,
  Main 3.3, Axioms 15 s.

## Not done

- Fáry's theorem; the triangle-free planar upper bound `va_f ≤ 2` (Raspaud–Wang / Euler);
  non-attainment of the supremum; exact values of `va_f(G(D,k))`. See README.
- No negative-control file: the results are general theorems, not certificate checks, so there
  is no certificate to corrupt. The kernel checks in `Sanity.lean` are positive controls of the
  definition.
