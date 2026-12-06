# Lean proof: planar fractional vertex-arboricity (BKKP Conjecture 1.1 false; records; sup ≥ 44/21)

**Status (2026-12-06): milestones 1–3 complete and fully formal, plus the n = 47 record.**
Lean 4.29.1 + Mathlib v4.29.1. There is no `sorry`, `native_decide`, `Lean.ofReduceBool` or
`axiom`. `#print axioms` of every main theorem (`PlanarBkkp/Axioms.lean`, printed during the
build) shows only `propext`, `Classical.choice` and `Quot.sound`. Clean build: 2 min 59 s wall
(8 threads, peak RSS 12.8 GB).

The definitions (`IsPlanar` = straight-line plane drawing, `fracVertexArboricity` in LP form,
`fracVertexArboricityBKKP` in BKKP's measure form) are a verbatim copy of
`../../lean/Bkkp/Statement.lean` (the definitions used for W12). The conjecture and supremum statements are in
`PlanarBkkp/Conj.lean`.

## Main theorems (`PlanarBkkp/Main.lean`, `PlanarBkkp/Family.lean`)

```lean
-- Milestone 1: BKKP Conjecture 1.1 (every planar graph has va_f ≤ 2) is false, all three forms
theorem Bkkp.bkkp_conjecture11_false          : ¬ BKKPConjecture11
theorem Bkkp.bkkp_conjecture11_bkkp_false     : ¬ BKKPConjecture11BKKP
theorem Bkkp.bkkp_conjecture11_attained_false : ¬ BKKPConjecture11Attained
theorem Bkkp.planar_n25 : IsPlanar N25.G ∧ fracVertexArboricity N25.G = 27 / 13 ∧
    (27 / 13 : ℝ) ≤ fracVertexArboricityBKKP N25.G ∧ (2 : ℝ) < 27 / 13

-- Milestone 2: planar graphs above 52/25 (NPPZ's value), exact values
theorem Bkkp.planar_record_n35 : IsPlanar N35.G ∧ fracVertexArboricity N35.G = 25 / 12 ∧
    (25 / 12 : ℝ) ≤ fracVertexArboricityBKKP N35.G ∧ (52 / 25 : ℝ) < 25 / 12
theorem Bkkp.planar_record_n47 : … = 71 / 34 …     -- same shape
theorem Bkkp.planar_record_n59 : … = 94 / 45 …     -- same shape

-- Milestone 3: the bipyramid chain G_j (../PROOF.md §1–5), for every j
theorem Bkkp.planar_family (j : ℕ) :
    IsPlanar (gB j) ∧ (NB j : ℝ) / (sB j + 3 : ℕ) ≤ fracVertexArboricity (gB j) ∧
      (NB j : ℝ) / (sB j + 3 : ℕ) ≤ fracVertexArboricityBKKP (gB j) ∧
      44 * (sB j + 3) = 21 * NB j + 79
theorem Bkkp.planarSupAtLeast_44_21     : PlanarSupAtLeast (44 / 21)
theorem Bkkp.planarSupAtLeastBKKP_44_21 : PlanarSupAtLeastBKKP (44 / 21)
--   PlanarSupAtLeast c := ∀ ε > 0, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
--     (G : SimpleGraph V), IsPlanar G ∧ c - ε < fracVertexArboricity G
theorem Bkkp.planar_family_one : IsPlanar (gB 1) ∧ Fintype.card (Bool ⊕ VB 1) = 355 ∧
    (585 / 281 : ℝ) ≤ fracVertexArboricity (gB 1) ∧ (585 / 281 : ℝ) ≤ fracVertexArboricityBKKP (gB 1) ∧
    (52 / 25 : ℝ) < 585 / 281
theorem Bkkp.planar_family_two : … card = 1066 ∧ 1773/848 ≤ va_f (both forms) ∧ 209/100 < 1773/848
```

Here `sB 0 = 89`, `sB (j+1) = 3 sB j + 11`, `NB 0 = 189`, `NB (j+1) = 3 NB j + 18`. In the
notation of [`../PROOF.md`](../PROOF.md), `sB j + 3 = s_j + 2`.

## Layout

| File | Content |
|---|---|
| `Statement.lean`, `Duality.lean`, `Forest.lean` | copied from `../../lean/Bkkp/` (definitions; weak duality; forest certificates) |
| `Planar.lean` | copied from the `planar-fvs-lp-gap` repository: integer drawings ⇒ `IsPlaneDrawing` |
| `Conj.lean` | Conjecture 1.1 (LP, measure, attainment forms); `PlanarSupAtLeast` |
| `Check.lean`, `CheckSound.lean` | Boolean checks (planarity, cycle certificates, pruned piece enumeration, forest covers) and their soundness |
| `Lower.lean` | weight bound ⇒ `va_f ≥ N/M`; checked cover ⇒ `va_f ≤ T/D` |
| `N25*.lean`, `N35*.lean`, `N47*.lean`, `N59*.lean` | the four witnesses of `../witnesses/` (generated data; the kernel re-checks all of it) |
| `Glue.lean` | the edge-gluing calculus on profiles (`glue`, `glue_prof`, `glue_prof_off`) |
| `GlueDraw.lean` | drawing a glued graph: child drawn in a lens along the host edge (`glue_good`) |
| `HostCert.lean` | integer host drawings + lenses + separating functionals ⇒ `HostDraw` |
| `FamilyData.lean`, `Family.lean` | Milestone 3 (generated data, re-checked by the kernel) |
| `Main.lean`, `Axioms.lean` | statements; axiom audit |
| `dev/NegControls.lean` | negative controls (corrupted data ⇒ the kernel check returns `false`) |

## What is and is not formalised

- Formalised: everything in the statements above, including the planarity of every `G_j`
  (by induction, from a recursive drawing) and the exact values for n = 25, 35, 47, 59.
- Only the easy direction of gluing is used (a forest restricted to a piece is a forest). That
  is all the lower bounds need.
- `IsPlanar` means a straight-line plane drawing. It is equivalent to combinatorial planarity by
  Fáry's theorem, which is not formalised here and not needed: the drawings are explicit.
- Not formalised, and not claimed in this repository: a further computer-assisted bound
  sup ≥ 21/10 from a second chain of gadgets.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```
cd planar/lean
lake exe cache get        # Mathlib binaries
ulimit -s unlimited       # the kernel evaluates large certificate checks
lake build                # prints the axiom audit (PlanarBkkp/Axioms.lean)
lake env lean dev/NegControls.lean   # 17 corrupted-data controls, each check returns false
```

`python check_planar.py` (one directory up) compares the edge lists, weights and SHA-256
headers of the `N*Data.lean` files with the JSON witnesses.
