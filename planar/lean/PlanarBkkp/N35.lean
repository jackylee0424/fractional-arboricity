import PlanarBkkp.Lower
import PlanarBkkp.N35Data

/-!
# The 35-vertex planar graph with `va_f = 25/12 > 52/25` (Milestone 2)

`N35.G = gOf 35 edges` is the graph of `planar/witnesses/rec-n35.json`
(edge list and weights copied in `N35Data.lean`; sha256 in its header): an 11-vertex
triangulation (the host, vertices `0 … 10`) with NPPZ's gadget `W` glued on the three edges
`01`, `56`, `78`. Total weight 50; every acyclic set has weight `≤ 24` (`weight_le`, from the
three `W` profiles `(5, 4, 4, 2)` and an enumeration of the host), so `va_f ≥ 50/24 = 25/12`;
an explicit forest cover gives `va_f ≤ 25/12`.
-/

namespace Bkkp.Pl.N35

open Bkkp

/-- The witness graph. -/
abbrev G : SimpleGraph (Fin 35) := gOf 35 edges

theorem planar : IsPlanar G := gOf_planar (Q := pos) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prof0 : ProfOK 35 edges wts (ord0.map Prod.fst) [0, 1] tab0 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof1 : ProfOK 35 edges wts (ord1.map Prod.fst) [5, 6] tab1 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof2 : ProfOK 35 edges wts (ord2.map Prod.fst) [7, 8] tab2 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

/-- **Every acyclic set has weight at most 24.** -/
theorem weight_le (F : Finset (Fin 35)) (hF : IsAcyclicSet G F) :
    ∑ v ∈ F, wOf wts v.val ≤ M := by
  refine weight_le_of_root (prof_of_check [] [M] ordRoot kids ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) F hF
  intro k hk
  simp only [kids, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact prof0
  · exact prof1
  · exact prof2

theorem lower : (∀ k x, IsFracArborization G k x → (25 / 12 : ℝ) ≤ k) ∧
    (∀ k φ, IsMeasureArborization G k φ → (25 / 12 : ℝ) ≤ k) := by
  have := lower_bounds (n := 35) (E := edges) (W := wts) (N := 50) (M := 24) (by norm_num)
    (by norm_num) (by decide +kernel) weight_le
  norm_num at this ⊢
  exact this

theorem le_fracVertexArboricity : (25 / 12 : ℝ) ≤ fracVertexArboricity G :=
  Bkkp.le_fracVertexArboricity lower.1

theorem le_fracVertexArboricityBKKP : (25 / 12 : ℝ) ≤ fracVertexArboricityBKKP G :=
  Bkkp.le_fracVertexArboricityBKKP lower.2

theorem fracVertexArboricity_le : fracVertexArboricity G ≤ 25 / 12 := by
  have := vaf_le_of_cover (n := 35) (E := edges) cover coverD coverT (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : ((coverT : ℝ) / coverD) = 25 / 12 := by norm_num [coverT, coverD]
  rw [e] at this; exact this

/-- **`va_f(N35) = 25/12`.** -/
theorem fracVertexArboricity_eq : fracVertexArboricity G = 25 / 12 :=
  le_antisymm fracVertexArboricity_le le_fracVertexArboricity

end Bkkp.Pl.N35
