# Lean proof: sup va_f = 2 over bipartite planar graphs

**Status (2026-12-05): complete, fully formal, including planarity of the whole family.**
Lean 4.29.1 + Mathlib v4.29.1. No `sorry`, no `native_decide`, no `Lean.ofReduceBool`, no
`axiom`; `#print axioms` of every main theorem shows only `propext`, `Classical.choice`,
`Quot.sound`. Clean build: about 38 s wall, 55 s CPU, 6.4 GB peak RSS (8 threads). The record of
the work and all axiom outputs: `LOG.md`.

This formalises [`../PROOF.md`](../PROOF.md) (the nested-twins family `G(D,k)`), as refereed in
[`../REVIEW.md`](../REVIEW.md) ("CORRECT WITH FIXES").

## Main theorems (`SupBkkp/Main.lean`)

```lean
-- every member: bipartite, planar, and the lower bound (both forms of va_f)
theorem Bkkp.Sup.famGraph_spec (D k : ℕ) (hD : 1 ≤ D) (hk : 1 ≤ k) :
    (famGraph D k).Colorable 2 ∧ IsPlanar (famGraph D k) ∧
    ((2 * D + 1) * k : ℝ) / ((D + 1) * k + D) ≤ fracVertexArboricity (famGraph D k) ∧
    1 / (((D : ℝ) + 1) / (2 * D + 1) + D / k) ≤ fracVertexArboricity (famGraph D k) ∧
    ((2 * D + 1) * k : ℝ) / ((D + 1) * k + D) ≤ fracVertexArboricityBKKP (famGraph D k) ∧
    1 / (((D : ℝ) + 1) / (2 * D + 1) + D / k) ≤ fracVertexArboricityBKKP (famGraph D k)

-- the headline statement
theorem Bkkp.Sup.exists_bipartite_planar_gt (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Colorable 2 ∧ IsPlanar G ∧ 2 - ε < fracVertexArboricity G ∧
        2 - ε < fracVertexArboricityBKKP G

-- the supremum, as a least upper bound and as sSup (both forms)
theorem Bkkp.Sup.isLUB_bipartitePlanarValues     : IsLUB bipartitePlanarValues 2
theorem Bkkp.Sup.sSup_bipartitePlanarValues      : sSup bipartitePlanarValues = 2
theorem Bkkp.Sup.isLUB_bipartitePlanarValuesBKKP : IsLUB bipartitePlanarValuesBKKP 2
theorem Bkkp.Sup.sSup_bipartitePlanarValuesBKKP  : sSup bipartitePlanarValuesBKKP = 2
--   bipartitePlanarValues = {r | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
--     (G : SimpleGraph V), G.Colorable 2 ∧ IsPlanar G ∧ r = fracVertexArboricity G}

-- consequences for triangle-free planar graphs
theorem Bkkp.Sup.no_bound_below_two (c : ℝ) (hc : c < 2) :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        G.CliqueFree 3 → IsPlanar G → fracVertexArboricity G ≤ c) ∧
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.CliqueFree 3 → IsPlanar G → fracVertexArboricityBKKP G ≤ c)
theorem Bkkp.Sup.bkkp_conjecture_false : ¬ BKKPConjecture ∧ ¬ BKKPConjectureBKKP

-- concrete members
theorem Bkkp.Sup.famGraph_3_26 :   -- 18,982 vertices, va_f ≥ 182/107 > 1.7
    Fintype.card (TV 26 2) = 18982 ∧ (famGraph 3 26).Colorable 2 ∧ IsPlanar (famGraph 3 26) ∧
      17 / 10 < fracVertexArboricity (famGraph 3 26) ∧
      17 / 10 < fracVertexArboricityBKKP (famGraph 3 26)
theorem Bkkp.Sup.famGraph_2_17 :   -- 325 vertices, va_f ≥ 85/53 > 8/5
    ... (same shape, with 8 / 5)
```

Supporting results: `Bkkp.Sup.acyclic_weight_le` (the weight bound), `famGraph_lower`,
`famGraph_lower_BKKP` (Milestone 1), `fracVertexArboricity_le_two`,
`fracVertexArboricityBKKP_le_two`, `isLUB_bipartiteValues`, `sSup_bipartiteValues` (Milestone 2,
bipartite without planarity), `famGraph_planar` (Milestone 3), `card_TV` (vertex count).

## Definitions

`SupBkkp/Statement.lean` and `SupBkkp/Duality.lean` are **verbatim copies** of
`../../lean/Bkkp/Statement.lean` and `../../lean/Bkkp/Duality.lean` (only the import path differs;
checked with `diff`). So `IsPlanar` (a straight-line plane drawing: injective, no vertex on a
non-incident edge, two edges meet only in common endpoints), `IsAcyclicSet`,
`IsFracArborization`, `fracVertexArboricity` (LP form, `sInf` over a nonempty set),
`IsMeasureArborization`, `fracVertexArboricityBKKP` (BKKP's measure form, most permissive
reading) and `BKKPConjecture` are exactly those of the refutation in `../../lean/`; see
`../../lean/README.md` for why they are faithful.

**Bipartite** is Mathlib's `G.Colorable 2`.

**The family** (`SupBkkp/Family.lean`): the vertex types are built by recursion,

- `Gd k 0 = Fin k` (the `k` singles of `T_0`),
- `Gd k (j+1) = Fin k × (Bool ⊕ Gd k j)` (block `i`: pair vertex `(i, inl s)` or a vertex
  `(i, inr g)` of the inner `T_j`),
- `TV k j = Bool ⊕ Gd k j` (the gadget with its two terminals `inl false`, `inl true`).

`tgraph k j : SimpleGraph (TV k j)`: a terminal is adjacent to exactly the top vertices (all
singles of `T_0`; the pairs `(i, inl s)` of `T_{j+1}`), and `(i, t) ~ (i', t')` in `T_{j+1}` iff
`i = i'` and `t ~ t'` in `tgraph k j`. **`famGraph D k := tgraph k (D - 1)`** is `G(D,k)`: the
hub pair with `T_{D-1}` on it. Since `Gd k (j+1) = Fin k × TV k j`, block `i` is literally a copy
of `TV k j` whose terminals are the block's pair. The colouring `tcol` (terminals `false`, top
vertices `true`, alternating with depth) is proper (`tgraph_colorable`).

**Faithfulness of `famGraph` to PROOF.md** (not needed for the main theorems, which quantify
over all bipartite planar graphs, but checked):
- `card_TV`: `|V(G(D,k))| = 2 + 2k + … + 2k^(D-1) + k^D` (proved for all `D, k`);
- `Sanity.lean`: kernel-checked (`decide +kernel`) vertex and edge counts
  `(D,k) = (2,2): 10, 16; (2,3): 17, 30; (3,2): 22, 40`, equal to the referee's table;
- `../compare_referee.py`: a Python mirror of the Lean definitions (`../check_family.py`) is
  isomorphic, weights included, to the referee's independent construction
  (`../referee_check.py`) for 9 pairs `(D,k)` up to 53 vertices (networkx).

## How the proof works

| File | Content |
|---|---|
| `Statement.lean`, `Duality.lean` | copied definitions; weak duality for both forms |
| `Family.lean` | `Gd`, `TV`, `tgraph`, `famGraph`, colouring, weights `wG`/`wT`, `sum_wT` |
| `Weight.lean` | the forest bound (A)/(C) and `famGraph_lower(_BKKP)` (Milestone 1) |
| `Upper.lean` | `va_f ≤ 2` for 2-colourable graphs, both forms |
| `Supremum.lean` | `exists_famGraph_gt`, sup over bipartite graphs (Milestone 2) |
| `Drawing.lean` | the recursive straight-line drawing and `famGraph_planar` (Milestone 3) |
| `Sanity.lean` | `card_TV` and small kernel-checked counts |
| `Main.lean`, `Axioms.lean` | the theorems above and the axiom audit |

**Weights.** A vertex at depth `h` gets `k^(D-h)` (PROOF.md's weights times
`(2D+1) k^D`, the referee's scaling); total `(2D+1) k^D`. Recursively, the weights of block `i`
of `T_{j+1}` are the weights of its copy of `TV k j` (`wG_succ`).

**Forest bound** (`gadget_bound`, by induction on `j`, for every acyclic `S`):
(A) gadget weight `≤ (j+1) k^(j+1) + j k^j`; (C) if both terminals are in `S`,
`≤ j k^(j+1) + (j+1) k^j`. The key fact `top_unique`: two top vertices with both terminals form
a 4-cycle. Each block is an induced copy of `TV k j` (`acyclic_blk`, via `IsAcyclic.comap`), so
the restriction of `S` to a block is acyclic and the bounds add up over blocks; no local
maximisers are glued. These error terms are what the induction produces, slightly smaller than
PROOF.md's `ε_j`. Result (`acyclic_weight_le`): every acyclic set has weight at most
`(D+1) k^D + D k^(D-1)`. By weak duality, `va_f ≥ (2D+1) k / ((D+1) k + D)`, which is at least
PROOF.md's `1 / ((D+1)/(2D+1) + D/k)` (`sup_bound_le`). With `k = D` the bound is
`(2D+1)/(D+2) = 2 - 3/(D+2)`.

**Upper bound.** For a 2-colouring `c`, the two colour classes are independent, hence acyclic;
weight 1 on each is a fractional 2-arborization. Measure form: `[0,1]` for colour 0, `[1,2]` for
colour 1; for every `α ≠ 1` (almost every `α`) the vertices containing `α` are monochromatic.

**Planarity** (`Drawing.lean`, all `D` and all `k ≥ 1`). Standard frame of a gadget: terminals
at `(-1, 0)` and `(1, 0)`. Block `i` is drawn as the image of the drawing of `TV k j` under the
affine map `Φ k i (u, v) = (v/(8k), (4i + 2 - 2k + u)/(4k))`, which sends the closed diamond
`|x| + |y| ≤ 1` to a thin diamond around a vertical segment of the `y`-axis; the `k` diamonds are
disjoint and lie in the open diamond `|x| + |y| < 1`. In `T_0`, single `i` is at
`Φ k i (0,0)`. So all top vertices lie on the `y`-axis, the terminal edges form two fans, and
each inner gadget is a shrunken, rotated copy inside its block's 4-face. The induction
(`good_zero`, `good_succ`) proves `IsPlaneDrawing (tgraph k j) (posT k j)` together with "all
gadget vertices lie in the open diamond". The cases: fan/fan edges (`E1E1`), block/block edges
(disjoint diamonds, or pull back along the injective affine `Φ k i` and use the induction
hypothesis), fan/block (`E1_diamond`: a fan segment meets a block's closed diamond only at a
corner, which is a top vertex and, by the induction hypothesis, an endpoint of the block edge).
Everything reduces to linear inequalities over `ℝ` after parametrising segments. The drawing was
checked first in exact rational arithmetic by `../check_family.py` (11 pairs `(D,k)`, up to 208
edges).

## What is and is not formalised

Fully formal (kernel-checked, standard axioms):
- the weight bound and the lower bound on `va_f(G(D,k))` for all `D, k ≥ 1`, both forms;
- `va_f ≤ 2` for every finite bipartite graph, both forms;
- bipartiteness **and planarity of every `G(D,k)`** (general recursive drawing, not just
  instances);
- `sup = 2` over finite bipartite planar graphs, both forms, and that no `c < 2` bounds `va_f`
  on triangle-free planar graphs (so BKKP Conjecture 1.2 is false again, by an infinite family).

Not formalised / relies on outside facts:
- **Fáry's theorem** (straight-line planarity = planarity). As in `../../lean/`, only the trivial
  direction is used: a straight-line plane drawing is a plane drawing, so every `famGraph` is
  planar in the topological sense. Fáry is only needed to see that `IsPlanar` does not shrink
  the class in the upper-bound statements, and there the upper bound `va_f ≤ 2` is proved for
  *all* 2-colourable graphs, planar or not.
- **The upper bound for triangle-free planar graphs** (`va_f ≤ va ≤ 2`, Raspaud–Wang, or the
  referee's Euler-formula argument) is not formalised. So "sup over triangle-free planar graphs
  = 2" is formal only on the lower side (`no_bound_below_two`).
- **Non-attainment** of the supremum (`../PROOF.md`, Section 6: every finite bipartite graph has
  `va_f < 2` strictly) is not formalised.
- Exact values of `va_f(G(D,k))` are neither computed nor formalised (they play no role in the
  theorem).
- Milestone 3(a) (kernel-checked drawings of one or two concrete instances, as in
  `../../lean/Bkkp/W12.lean`) was **superseded** by the general planarity proof. The proved
  bound needs `n = 18,982` (`G(3,26)`) to exceed 1.7 and `n = 325` (`G(2,17)`) to exceed 8/5,
  far beyond what an edge-pair kernel check handles; both instances are instead corollaries of the general theorem
  (`famGraph_3_26`, `famGraph_2_17`). Kernel-checked small cases appear only as vertex/edge
  counts in `Sanity.lean`.

## Build

Needs [elan](https://github.com/leanprover/elan) (it installs the toolchain pinned in
`lean-toolchain`, Lean v4.29.1). From this directory:

```sh
lake exe cache get    # downloads prebuilt Mathlib v4.29.1 (a few GB)
lake build            # about 40 s and about 7 GB RAM with the Mathlib cache
```

The build prints the `#print axioms` output of `SupBkkp/Axioms.lean`; every theorem should
depend only on `[propext, Classical.choice, Quot.sound]`. Set `LEAN_NUM_THREADS` to limit
parallelism (the timings above used 8 threads). It was built and tested on Linux (WSL) only.

Python checks, from the parent directory `supremum/` (standard library; the second also needs
networkx):

```sh
python check_family.py && python compare_referee.py
```
