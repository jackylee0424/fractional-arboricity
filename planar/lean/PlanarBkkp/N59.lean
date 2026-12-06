import PlanarBkkp.Lower
import PlanarBkkp.N59Data

/-!
# The 59-vertex planar graph with `va_f = 94/45 > 52/25` (Milestone 2)

`N59.G = gOf 59 edges` is the graph of `planar/witnesses/rec-n59.json`
(edge list and weights copied in `N59Data.lean`; sha256 in its header): an 11-vertex
triangulation (the host, vertices `0 … 10`) with NPPZ's gadget `W` glued on six edges. Total
weight 94; every acyclic set has weight `≤ 45` (`weight_le`, from the six `W` profiles
`(5, 4, 4, 2)` and an enumeration of the host), so `va_f ≥ 94/45`; an explicit forest cover
gives `va_f ≤ 94/45`.
-/

namespace Bkkp.Pl.N59

open Bkkp

/-- The witness graph. -/
abbrev G : SimpleGraph (Fin 59) := gOf 59 edges

theorem planar : IsPlanar G := gOf_planar (Q := pos) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prof0 : ProfOK 59 edges wts (ord0.map Prod.fst) [0, 1] tab0 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof1 : ProfOK 59 edges wts (ord1.map Prod.fst) [2, 10] tab1 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof2 : ProfOK 59 edges wts (ord2.map Prod.fst) [4, 5] tab2 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof3 : ProfOK 59 edges wts (ord3.map Prod.fst) [5, 6] tab3 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof4 : ProfOK 59 edges wts (ord4.map Prod.fst) [6, 7] tab4 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof5 : ProfOK 59 edges wts (ord5.map Prod.fst) [7, 8] tab5 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

/-- **Every acyclic set has weight at most 45.** -/
theorem weight_le (F : Finset (Fin 59)) (hF : IsAcyclicSet G F) :
    ∑ v ∈ F, wOf wts v.val ≤ M := by
  refine weight_le_of_root (prof_of_check [] [M] ordRoot kids ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) F hF
  intro k hk
  simp only [kids, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prof0
  · exact prof1
  · exact prof2
  · exact prof3
  · exact prof4
  · exact prof5

theorem lower : (∀ k x, IsFracArborization G k x → (94 / 45 : ℝ) ≤ k) ∧
    (∀ k φ, IsMeasureArborization G k φ → (94 / 45 : ℝ) ≤ k) := by
  have := lower_bounds (n := 59) (E := edges) (W := wts) (N := 94) (M := 45) (by norm_num)
    (by norm_num) (by decide +kernel) weight_le
  norm_num at this ⊢
  exact this

theorem le_fracVertexArboricity : (94 / 45 : ℝ) ≤ fracVertexArboricity G :=
  Bkkp.le_fracVertexArboricity lower.1

theorem le_fracVertexArboricityBKKP : (94 / 45 : ℝ) ≤ fracVertexArboricityBKKP G :=
  Bkkp.le_fracVertexArboricityBKKP lower.2

set_option maxHeartbeats 0 in
theorem fracVertexArboricity_le : fracVertexArboricity G ≤ 94 / 45 := by
  have := vaf_le_of_cover (n := 59) (E := edges) cover coverD coverT (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : ((coverT : ℝ) / coverD) = 94 / 45 := by norm_num [coverT, coverD]
  rw [e] at this; exact this

/-- **`va_f(N59) = 94/45`.** -/
theorem fracVertexArboricity_eq : fracVertexArboricity G = 94 / 45 :=
  le_antisymm fracVertexArboricity_le le_fracVertexArboricity

end Bkkp.Pl.N59
