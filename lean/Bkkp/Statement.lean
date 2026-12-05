import Mathlib

/-!
# Bonamy–Kardoš–Kelly–Postle, Conjecture 1.2

Source: M. Bonamy, F. Kardoš, T. Kelly, L. Postle, *Fractional vertex-arboricity of planar
graphs*, arXiv:2009.12189 (v1, 25 Sep 2020), **Conjecture 1.2**:

> Every triangle-free planar graph has fractional vertex-arboricity at most 8/5.

This file only contains definitions; it is meant to be audited on its own. The refutation is
`Bkkp.bkkp_conjecture_false` (and its variants) in `Bkkp/Main.lean`.

* **Planar** (`IsPlanar`): the graph has a *straight-line plane drawing*: distinct points in
  `ℝ × ℝ` for the vertices, such that no vertex lies on the segment of an edge it does not
  belong to, and the segments of two different edges meet only in common endpoints. A
  straight-line drawing is in particular a plane drawing, so `IsPlanar G` implies that `G` is
  planar in the usual (topological) sense; conversely Fáry's theorem says that every finite
  simple planar graph has such a drawing. So for finite graphs `IsPlanar` *is* planarity, and
  for the refutation only the trivial direction (a straight-line drawing is a drawing) matters.
* **Triangle-free**: Mathlib's `G.CliqueFree 3`.
* **Fractional vertex-arboricity**, in two forms:
  * `IsFracArborization G k x` / `fracVertexArboricity`: the finite LP form (the standard one):
    nonnegative weights `x F` on vertex sets `F` that induce forests, total at most `k`, and
    every vertex covered with total weight at least 1. `va_f(G)` is the infimum of feasible `k`.
  * `IsMeasureArborization G k φ` / `fracVertexArboricityBKKP`: BKKP's own definition. Each
    vertex `v` gets a measurable set `φ v ⊆ (0, k)` of Lebesgue measure 1, and for every
    `α` the vertices `v` with `α ∈ φ v` induce a forest. `va_f(G)` is the infimum of such `k`.
    We formalise the most permissive reading (`φ v ⊆ [0, k]`, a forest for almost every `α`):
    it allows more `φ`, so its `va_f` is at most BKKP's, and the refutation transfers.
-/

namespace Bkkp

open Finset

variable {V : Type*}

/-! ### Planarity -/

/-- `p` is a straight-line plane drawing of `G`: injective on vertices, no vertex on the
segment of an edge not containing it, and segments of different edges meet only in common
endpoints. -/
def IsPlaneDrawing (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
  (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
  (∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ ({p u, p v} : Set (ℝ × ℝ)) ∩ {p x, p y})

/-- `G` is planar: it has a straight-line plane drawing (equivalent to planarity for finite
simple graphs by Fáry's theorem). -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, IsPlaneDrawing G p

/-! ### Fractional vertex-arboricity -/

/-- A vertex set `F` is acyclic if it induces a forest. -/
def IsAcyclicSet (G : SimpleGraph V) (F : Finset V) : Prop :=
  (G.induce (F : Set V)).IsAcyclic

/-- A fractional `k`-arborization of `G` in LP form: weights `x F ≥ 0` on vertex sets, nonzero
only on acyclic sets, of total weight at most `k`, such that every vertex lies in sets of total
weight at least 1. -/
def IsFracArborization [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℝ)
    (x : Finset V → ℝ) : Prop :=
  (∀ F, 0 ≤ x F) ∧
  (∀ F, x F ≠ 0 → IsAcyclicSet G F) ∧
  (∑ F, x F ≤ k) ∧
  (∀ v, 1 ≤ ∑ F ∈ univ.filter (fun F => v ∈ F), x F)

/-- The fractional vertex-arboricity `va_f(G)` (LP form): the infimum of all `k` for which a
fractional `k`-arborization exists. -/
noncomputable def fracVertexArboricity [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sInf {k : ℝ | ∃ x, IsFracArborization G k x}

open MeasureTheory in
/-- BKKP's definition, in its most permissive reading: a fractional `k`-arborization assigns to
each vertex `v` a measurable `φ v ⊆ [0, k]` of Lebesgue measure 1 such that for almost every
`α` the set `{v | α ∈ φ v}` induces a forest. (BKKP ask `φ v ⊆ (0, k)` and a forest for *every*
`α`; such a `φ` is in particular one of these, so a lower bound for this `va_f` is a lower bound
for theirs.) -/
def IsMeasureArborization (G : SimpleGraph V) (k : ℝ) (φ : V → Set ℝ) : Prop :=
  (∀ v, MeasurableSet (φ v)) ∧
  (∀ v, φ v ⊆ Set.Icc 0 k) ∧
  (∀ v, volume (φ v) = 1) ∧
  (∀ᵐ α : ℝ, (G.induce {v | α ∈ φ v}).IsAcyclic)

/-- `va_f(G)` with BKKP's measure-theoretic definition. -/
noncomputable def fracVertexArboricityBKKP (G : SimpleGraph V) : ℝ :=
  sInf {k : ℝ | ∃ φ, IsMeasureArborization G k φ}

/-! ### The conjecture -/

/-- **BKKP Conjecture 1.2** (LP form of `va_f`). -/
def BKKPConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.CliqueFree 3 → IsPlanar G → fracVertexArboricity G ≤ 8 / 5

/-- **BKKP Conjecture 1.2** with BKKP's measure-theoretic definition of `va_f`. -/
def BKKPConjectureBKKP : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → IsPlanar G → fracVertexArboricityBKKP G ≤ 8 / 5

/-- **BKKP Conjecture 1.2**, attainment form: every triangle-free planar graph has a
fractional `8/5`-arborization. (For a finite LP the infimum is attained, so this is the same
statement; the refutation below proves all three forms false directly.) -/
def BKKPConjectureAttained : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.CliqueFree 3 → IsPlanar G → ∃ x, IsFracArborization G (8 / 5) x

end Bkkp
