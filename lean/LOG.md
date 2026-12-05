# LOG: Lean proof that BKKP Conjecture 1.2 is false

Agent: Claude Opus 5.5 (sub-agent of the lead), 2026-12-05. Lean 4.29.1, Mathlib v4.29.1.
Built on Linux (WSL) with `lake build`, Mathlib from a local cache (no network, no rebuild).
File names below are the internal search names: `cand-005-n12` is `witnesses/W12.json` and
`cand-001-n16` is `witnesses/W16.json` in this repository.

## Design decisions

- **Planarity = straight-line plane drawing** (`IsPlanar`), not a rotation system. A straight-line
  drawing is a drawing, so the definition is sound for a refutation with no external theorem;
  Fáry's theorem makes it equivalent to planarity. The witness drawing has integer coordinates
  (from networkx's de Fraysseix–Pach–Pollack layout, scaled and jittered until in general
  position); the kernel checks general position and a strict-side separation for every pair of
  disjoint edges, and `isPlaneDrawing_of_cert` lifts this to segments in `ℝ × ℝ`.
- **Triangle-free** via an explicit proper 2-colouring and Mathlib's `Colorable.cliqueFree`.
- **va_f** in the LP form (`IsFracArborization`, `fracVertexArboricity = sInf …`) and in BKKP's
  measure form (`IsMeasureArborization`, most permissive reading: `φ v ⊆ [0,k]`, forest for
  a.e. `α`). Both sInf sets are shown nonempty, so the infimum statements are not vacuous.
- **Core lemma** (every acyclic set has weight ≤ 1): a list of 4-cycles of `G` such that every
  heavy vertex set contains one (all needed cycles turned out to be 4-cycles, so one walk lemma
  `not_isAcyclic_of_c4` suffices), and a kernel-evaluated pruned subset enumeration
  `subsetCheck` with a soundness proof by induction.
- **Duality** proved once for arbitrary `V`, for both forms.

## Milestones

### M1 (done): full refutation from cand-001-n16 (bitmask version) — superseded

- First version used a brute-force bitmask loop over all `2^n` masks (`checkAll`/`goodMask`,
  `Nat.testBit`). Fine for n = 12 (4,096 masks), but for n = 16 one chunk of 4,096 masks took
  27 s of kernel time and ~8 GB, and the full 65,536-mask check grew past 20 GB RSS; aborted.
- Mid-task the coordinator switched the primary target to the smaller certified witness
  `cand-005-n12` (12 vertices, 20 edges, ratio 37/23); cand-001-n16 kept as a second instance.

### M2 (done): both witnesses, pruned enumeration, sharpness for W12

- Replaced the bitmask loop by `subsetCheck` (heaviest vertices first; prune when the remaining
  weight cannot exceed `D`, or when the chosen set already contains a listed cycle). For W16
  this visits 2,615 nodes instead of 131,071; kernel time ~6 s.
- Added `W12.fracVertexArboricity_eq : fracVertexArboricity W12.G = 37/23` from the LP solution in
  `cand-005-n12.cover.json` (12 forests); acyclicity by an ordering certificate
  (`ForestCert`: each vertex has at most one later neighbour; `isAcyclic_of_forestCert`).
- Measure form generalised to the most permissive reading (closed interval, a.e. `α`).

`lake build` (clean, `rm -rf .lake/build` first, 4 threads pinned to the last 4 cores,
machine shared with another Lean build): **39 s wall, 53 s CPU, peak RSS 8.1 GB** (W16 is the
largest file: 21 s, mostly `pos_sep` over 16⁴ vertex quadruples; W12: 8 s). No warnings.

`#print axioms` (`Bkkp/Axioms.lean`, from the build log):

```
'Bkkp.bkkp_conjecture_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.bkkp_conjecture_bkkp_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.bkkp_conjecture_attained_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.bkkp_conjecture_false'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.W16.le_fracVertexArboricity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.W16.le_fracVertexArboricityBKKP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.W12.fracVertexArboricity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.W12.planar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bkkp.W12.cliqueFree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `native_decide`, `Lean.ofReduceBool` or `axiom` anywhere (grep of `Bkkp/`, `dev/`).

### Negative controls (done)

`dev/NegControls.lean` (3.6 s): each check rejects a corrupted certificate: threshold 22
instead of 23; an essential cycle removed (the first listed cycle is redundant, the second is
not); vertex 11's weight raised to 2; a non-cycle `[0,2,1,6]`; a degenerate `[0,2,0,2]`; a
4-cycle given as a forest; a forest in a bad order; an order missing a vertex; the drawing with
vertices 0 and 11 swapped; a recoloured vertex. All ten are proved false by the kernel.

### Data cross-check

The `edges` and `w` literals in `W12.lean` / `W16.lean` were compared programmatically with
the JSON files (edge lists identical in order; weights equal to the JSON weights times 23 / 22).

## Not done / possible follow-ups

- The Fáry / Heffter–Edmonds–Ringel equivalences are not formalised (not needed; see README).
- No upper bound `va_f ≤ 18/11` for W16 (only W12's sharpness was formalised).
