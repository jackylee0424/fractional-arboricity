import PlanarBkkp.Statement

/-!
# BKKP Conjecture 1.1 and the planar supremum question

Source: M. Bonamy, F. Kardoš, T. Kelly, L. Postle, *Fractional vertex-arboricity of planar
graphs*, arXiv:2009.12189 (v1, 25 Sep 2020), **Conjecture 1.1**:

> Every planar graph has fractional vertex-arboricity at most two.

(Refuted in the literature by Naserasr–Pham–Pujol–Zhou, arXiv:2505.16808, with a 34-vertex
graph of `va_f ≥ 52/25`.) The same paper asks whether `va_f ≤ 5/2 - ε` for all planar graphs,
for some `ε > 0`. The definitions (`IsPlanar`, `fracVertexArboricity`,
`fracVertexArboricityBKKP`, `IsFracArborization`) are those of `PlanarBkkp/Statement.lean`, a
verbatim copy of `lean/Bkkp/Statement.lean`. Triangles are allowed here.
-/

namespace Bkkp

/-- **BKKP Conjecture 1.1** (LP form of `va_f`): every planar graph has `va_f ≤ 2`. -/
def BKKPConjecture11 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsPlanar G → fracVertexArboricity G ≤ 2

/-- **BKKP Conjecture 1.1** with BKKP's measure-theoretic definition of `va_f`. -/
def BKKPConjecture11BKKP : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G → fracVertexArboricityBKKP G ≤ 2

/-- **BKKP Conjecture 1.1**, attainment form: every planar graph has a fractional
`2`-arborization. -/
def BKKPConjecture11Attained : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsPlanar G → ∃ x, IsFracArborization G 2 x

/-- `c` is a lower bound for the supremum of `va_f` (LP form) over finite planar graphs:
for every `ε > 0` some planar graph has `va_f > c - ε`. (Stated without `sSup`, so that it
does not depend on the set of values being bounded above.) -/
def PlanarSupAtLeast (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    IsPlanar G ∧ c - ε < fracVertexArboricity G

/-- The same with BKKP's measure-theoretic `va_f`. -/
def PlanarSupAtLeastBKKP (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    IsPlanar G ∧ c - ε < fracVertexArboricityBKKP G

end Bkkp
