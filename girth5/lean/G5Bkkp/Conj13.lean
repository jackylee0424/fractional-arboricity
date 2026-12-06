import G5Bkkp.Statement

/-!
# BKKP Conjecture 1.3

Source: M. Bonamy, F. Kardoš, T. Kelly, L. Postle, *Fractional vertex-arboricity of planar
graphs*, arXiv:2009.12189 (v1, 25 Sep 2020), **Conjecture 1.3**:

> Every planar graph of girth at least five has fractional vertex-arboricity at most 10/7.

`IsPlanar`, `fracVertexArboricity` (LP form), `fracVertexArboricityBKKP` (BKKP's measure form)
and `IsFracArborization` are those of `G5Bkkp/Statement.lean`, a verbatim copy of
`lean/Bkkp/Statement.lean` (see `lean/README.md` for why they are faithful).

**Girth.** The hypothesis is `5 ≤ G.egirth`, with Mathlib's extended girth `egirth` (the
infimum of the lengths of cycles, `⊤` for a forest). By `five_le_egirth_iff` it says exactly
that every cycle has length at least 5 (`NoShortCycle`), the usual meaning of "girth at least
five" (forests included, their girth being `∞`). Mathlib's `G.girth` is `egirth.toNat`, which is
`0` for forests; `five_le_egirth_iff_girth` shows `5 ≤ G.egirth ↔ G.IsAcyclic ∨ 5 ≤ G.girth`,
and `BKKPConjecture13Girth` is the variant with `5 ≤ G.girth` (it only drops forests, so it is a
weaker conjecture; it is refuted too).
-/

namespace Bkkp

variable {V : Type*}

/-- Every cycle of `G` has length at least 5. -/
def NoShortCycle (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (w : G.Walk v v), w.IsCycle → 5 ≤ w.length

theorem five_le_egirth_iff (G : SimpleGraph V) : 5 ≤ G.egirth ↔ NoShortCycle G := by
  rw [SimpleGraph.le_egirth]
  refine forall_congr' fun v => forall_congr' fun w => imp_congr_right fun _ => ?_
  exact_mod_cast Iff.rfl

theorem five_le_egirth_iff_girth (G : SimpleGraph V) :
    5 ≤ G.egirth ↔ G.IsAcyclic ∨ 5 ≤ G.girth := by
  by_cases hG : G.IsAcyclic
  · simp [SimpleGraph.egirth_eq_top.2 hG, hG]
  · have hne : G.egirth ≠ ⊤ := mt SimpleGraph.egirth_eq_top.1 hG
    simp only [hG, false_or, SimpleGraph.girth]
    rw [← ENat.coe_toNat hne]
    exact_mod_cast Iff.rfl

/-- **BKKP Conjecture 1.3** (LP form of `va_f`). -/
def BKKPConjecture13 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsPlanar G → 5 ≤ G.egirth → fracVertexArboricity G ≤ 10 / 7

/-- **BKKP Conjecture 1.3** with BKKP's measure-theoretic definition of `va_f`. -/
def BKKPConjecture13BKKP : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → 5 ≤ G.egirth → fracVertexArboricityBKKP G ≤ 10 / 7

/-- **BKKP Conjecture 1.3**, attainment form: a fractional `10/7`-arborization exists. -/
def BKKPConjecture13Attained : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsPlanar G → 5 ≤ G.egirth → ∃ x, IsFracArborization G (10 / 7) x

/-- The variant with Mathlib's `girth` (`0` for forests, so forests are excluded). -/
def BKKPConjecture13Girth : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsPlanar G → 5 ≤ G.girth → fracVertexArboricity G ≤ 10 / 7

end Bkkp
