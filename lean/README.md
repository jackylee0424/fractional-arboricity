# Lean proof: BKKP Conjecture 1.2 is false

**Status (2026-12-05): complete.** `Bkkp.bkkp_conjecture_false : ¬ BKKPConjecture` builds with
Lean 4.29.1 + Mathlib v4.29.1, with no `sorry` and no `native_decide`; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound` (no `Lean.ofReduceBool`). Measurements and the
recorded axiom output: `LOG.md`.

The conjecture (Bonamy–Kardoš–Kelly–Postle, arXiv:2009.12189 v1, Conjecture 1.2): *every
triangle-free planar graph has fractional vertex-arboricity at most 8/5.*

## Main theorems (`Bkkp/Main.lean`, `Bkkp/W12.lean`)

```lean
theorem Bkkp.bkkp_conjecture_false          : ¬ BKKPConjecture          -- LP form of va_f
theorem Bkkp.bkkp_conjecture_bkkp_false     : ¬ BKKPConjectureBKKP      -- BKKP's measure form
theorem Bkkp.bkkp_conjecture_attained_false : ¬ BKKPConjectureAttained  -- "∃ fractional 8/5-arborization"
theorem Bkkp.bkkp_conjecture_false'         : ¬ BKKPConjecture          -- from the 16-vertex witness

theorem Bkkp.W12.cliqueFree                 : W12.G.CliqueFree 3
theorem Bkkp.W12.planar                     : IsPlanar W12.G
theorem Bkkp.W12.le_of_fracArborization     : IsFracArborization W12.G k x → 37/23 ≤ k
theorem Bkkp.W12.le_of_measureArborization  : IsMeasureArborization W12.G k φ → 37/23 ≤ k
theorem Bkkp.W12.fracVertexArboricity_eq    : fracVertexArboricity W12.G = 37/23
theorem Bkkp.W12.le_fracVertexArboricityBKKP : 37/23 ≤ fracVertexArboricityBKKP W12.G
theorem Bkkp.W16.le_fracVertexArboricity    : 18/11 ≤ fracVertexArboricity W16.G
```

`37/23 > 8/5` because `37·5 = 185 > 184 = 8·23`.

## Witnesses

| Lean | JSON (sha256) | n | m | bound |
|---|---|---|---|---|
| `W12.G` | `witnesses/W12.json` (`e8265152…`) | 12 | 20 | `va_f = 37/23` (both bounds proved) |
| `W16.G` | `witnesses/W16.json` (`d73823c3…`) | 16 | 28 | `va_f ≥ 18/11` |

The edge lists and weights are copied verbatim from the JSON files (full sha256 in the file
headers). Both graphs are bipartite quadrangulations.

## Definitions (`Bkkp/Statement.lean`, meant to be audited on its own)

- **Graph:** `SimpleGraph V` on a `Fintype` (the witnesses: `graphOf edges : SimpleGraph (Fin n)`,
  `u ~ v ↔ u ≠ v ∧ ((u,v) ∈ edges ∨ (v,u) ∈ edges)`).
- **Triangle-free:** Mathlib's `G.CliqueFree 3` (proved from an explicit proper 2-colouring via
  `Colorable.cliqueFree`).
- **Planar:** `IsPlanar G := ∃ p : V → ℝ × ℝ, IsPlaneDrawing G p`, a *straight-line plane
  drawing*: `p` injective; no vertex lies on the closed segment `segment ℝ (p u) (p v)` of an edge
  `uv` not containing it; segments of two different edges meet only in common endpoints.
  - **Why it is faithful.** A straight-line plane drawing is a plane drawing (segments are Jordan
    arcs), so `IsPlanar G` ⟹ `G` planar in the topological sense, with no theorem needed. That is
    the direction a refutation uses (the witness is planar). Conversely, Fáry's theorem
    (Wagner 1936, Fáry 1948, Stein 1951) gives every finite simple planar graph a straight-line
    plane drawing, so `IsPlanar` is exactly planarity for finite simple graphs and the conjecture
    statement is not weakened.
  - **Why not a rotation system.** The suggested definition (genus-0 rotation system with
    V − E + F = 2) is equivalent only via the Heffter–Edmonds–Ringel correspondence, which would
    stay unformalised. The drawing definition needs no such theorem, and the proof that the
    witness satisfies it is a finite integer computation plus elementary real geometry
    (`Bkkp/Planar.lean`).
  - **The drawing used for `W12.G`** (integer coordinates, vertex 0 … 11):
    `(-1,2) (178,20) (198,1) (181,11) (151,29) (98,101) (48,41) (131,62) (128,51) (100,69)
    (102,88) (100,78)`. The kernel checks that no three of these points are collinear and that, for
    every two disjoint edges, one edge lies strictly on one side of the line through the other;
    `isPlaneDrawing_of_cert` turns that into `IsPlaneDrawing` over ℝ.
- **Acyclic set:** `IsAcyclicSet G F := (G.induce (F : Set V)).IsAcyclic` (Mathlib's `IsAcyclic`:
  the induced graph has no cycle).
- **va_f, LP form:** `IsFracArborization G k x`: `x : Finset V → ℝ`, `x ≥ 0`, `x F ≠ 0 → F`
  acyclic, `Σ_F x F ≤ k`, and `1 ≤ Σ_{F ∋ v} x F` for every `v`.
  `fracVertexArboricity G := sInf {k | ∃ x, IsFracArborization G k x}`. The set is nonempty
  (singletons, `fracArborization_exists`), so the infimum is a genuine infimum, not `sInf ∅ = 0`.
- **va_f, BKKP's definition:** `IsMeasureArborization G k φ`: each `φ v ⊆ [0, k]` measurable with
  Lebesgue measure 1, and for almost every `α : ℝ` the set `{v | α ∈ φ v}` induces a forest.
  `fracVertexArboricityBKKP G := sInf {k | ∃ φ, …}` (nonempty: disjoint unit intervals,
  `measureArborization_exists`). BKKP ask `φ v ⊆ (0, k)` and a forest for *every* `α`; the
  formal version is the most permissive reading (closed interval, almost every `α`), which only
  admits more `φ` and so gives a smaller-or-equal `va_f`. A lower bound for it is therefore a
  lower bound for BKKP's, whichever endpoint convention one reads.
- **The conjecture:** `BKKPConjecture := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
  G.CliqueFree 3 → IsPlanar G → fracVertexArboricity G ≤ 8/5`, and the same with
  `fracVertexArboricityBKKP` (`BKKPConjectureBKKP`), and the attainment form
  `∃ x, IsFracArborization G (8/5) x` (`BKKPConjectureAttained`).

## How the proof works

| File | Role |
|---|---|
| `Statement.lean` | definitions only |
| `Planar.lean` | `orient`, segment lemmas, `isPlaneDrawing_of_cert` (integer certificate ⟹ drawing over ℝ) |
| `Check.lean` | `graphOf`, 2-colouring ⟹ `CliqueFree 3`, a 4-cycle in `S` ⟹ `G[S]` not acyclic, bitmask check ⟹ every acyclic set has weight ≤ D (`weight_le_of_check`) |
| `Duality.lean` | weak duality for both forms of va_f: `y(F) ≤ M` on acyclic sets ⟹ `y(V) ≤ k·M` |
| `Forest.lean` | upper bounds: an ordering certificate ⟹ `IsAcyclicSet`; a weighted forest list ⟹ `IsFracArborization` |
| `W12.lean`, `W16.lean` | the witnesses and their kernel checks (`decide +kernel`) |
| `Main.lean`, `Axioms.lean` | the theorems and the axiom audit |

- **Core lemma** (`W12.acyclic_weight_le`): with the weights scaled to integers (×23), every acyclic
  `F` has `Σ_{v∈F} w v ≤ 23`. Certificate: 21 four-cycles of `G` (each re-checked to be a 4-cycle,
  `cycles_ok`) such that every vertex set of weight > 23 contains one of them. The kernel runs
  `subsetCheck` (`subsets_ok`): an enumeration of all 2¹² subsets along a fixed vertex order
  (`order_ok`: every vertex exactly once), pruned when even all remaining vertices keep the
  weight ≤ 23 or the chosen vertices already contain a listed cycle. For `W16` the same with 40
  four-cycles over 2¹⁶ subsets (2,615 search nodes instead of 131,071). `weight_le_of_check` is
  proved once for any `n` (`subsetCheck_sound`, by induction on the vertex list), and a
  contained 4-cycle gives a cycle walk in `G.induce F` (`not_isAcyclic_of_c4`).
- **Duality** (`sum_le_of_fracArborization`): `y(V) ≤ Σ_v y_v Σ_{F∋v} x_F = Σ_F x_F y(F) ≤ M·Σ_F x_F
  ≤ M·k`. Measure form (`sum_le_of_measureArborization`): `Σ_v y_v·|φ v| = ∫ Σ_v y_v 1_{φ v} ≤
  ∫_{(0,k)} M = M·k` (lintegral over ENNReal).
- **Sharpness for W12** (`fracVertexArboricity_eq`): the LP solution in
  `witnesses/W12.cover.json` (12 forests, weights summing to 37/23) is checked directly; each
  forest is listed so that every vertex has at most one neighbour later in the list, which rules
  out cycles (`isAcyclic_of_forestCert`).

All generated data (`cycles`, `pos`, `colour`, `cover`) is untrusted; the kernel re-checks every
claim and the soundness lemmas hold for any certificate. `dev/NegControls.lean` shows that the
checks reject corrupted certificates (lower threshold, an essential cycle dropped, a weight
raised, a fake 4-cycle, a 4-cycle as "forest", a bad forest order, a drawing with two vertices
swapped, a bad colouring).

## Modelling caveats

- **Planarity** is the straight-line definition above. It is sound for the refutation without
  any external theorem; its equivalence to topological planarity (Fáry) is classical and not
  formalised (it is needed only to argue the conjecture was not *weakened*, and it is not: the
  formal conjecture quantifies over a class that equals the planar graphs).
- **The measure form** is formalised in its most permissive reading (see above), so the
  refutation holds for every reading of BKKP's endpoint and "every α" conventions.
- **The LP form** is the standard definition of `va_f` (it is how BKKP's measure definition is
  evaluated in practice). The refutation is proved for BKKP's measure-theoretic definition too,
  so no LP-equivalence theorem is needed.
- Graphs are finite simple graphs on a `Fintype` in `Type` (universe 0), as in the paper.

## Build

Needs [elan](https://github.com/leanprover/elan) (it installs the toolchain pinned in
`lean-toolchain`, Lean v4.29.1). From this directory:

```sh
lake exe cache get    # downloads prebuilt Mathlib v4.29.1 (a few GB)
lake build            # about 40 s with the Mathlib cache; prints the axiom audit
```

The build prints the `#print axioms` output of `Bkkp/Axioms.lean`; every theorem should depend
only on `[propext, Classical.choice, Quot.sound]`.

Notes: the kernel evaluation of the subset check is deeply recursive. The lakefile passes
`--tstack=4000000`; on Linux or macOS also run `ulimit -s unlimited` in the shell before
`lake build` if it fails with a stack overflow. Peak memory was about 8 GB (4 threads; set
`LEAN_NUM_THREADS` to limit). It was built and tested on Linux (WSL) only.

Negative controls (after a build, from this directory):

```sh
lake env lean --tstack=4000000 dev/NegControls.lean
```

## Regenerating the certificate data (needs networkx)

The generated literals in `W12.lean` / `W16.lean` are untrusted; the kernel re-checks them.
To regenerate them:

```sh
cd gen
python gen_instance.py ../../witnesses/W12.json   # colouring, drawing, cycles
python gen_forests.py ../../witnesses/W12.json ../../witnesses/W12.cover.json
```
