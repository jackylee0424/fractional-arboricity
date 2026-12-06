import PlanarBkkp.Lower
import PlanarBkkp.N47Data

/-!
# The 47-vertex planar graph with `va_f = 71/34 > 52/25` (Milestone 2)

`N47.G = gOf 47 edges` is the graph of `planar/witnesses/rec-n47.json`
(edge list and weights copied in `N47Data.lean`; sha256 in its header): a 7-vertex
host, the pentagonal bipyramid (rim `0 … 4`), with NPPZ's gadget `W` glued on the five rim
edges `01`, `04`, `12`, `23`, `34`. Total weight 71; every acyclic set has weight `≤ 34`
(`weight_le`, from the five `W` profiles `(5, 4, 4, 2)` and an enumeration of the host), so
`va_f ≥ 71/34`; an explicit forest cover (denominator 152456) gives `va_f ≤ 71/34`.
-/

namespace Bkkp.Pl.N47

open Bkkp

/-- The witness graph. -/
abbrev G : SimpleGraph (Fin 47) := gOf 47 edges

theorem planar : IsPlanar G := gOf_planar (Q := pos) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prof0 : ProfOK 47 edges wts (ord0.map Prod.fst) [0, 1] tab0 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof1 : ProfOK 47 edges wts (ord1.map Prod.fst) [0, 4] tab1 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof2 : ProfOK 47 edges wts (ord2.map Prod.fst) [1, 2] tab2 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof3 : ProfOK 47 edges wts (ord3.map Prod.fst) [2, 3] tab3 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof4 : ProfOK 47 edges wts (ord4.map Prod.fst) [3, 4] tab4 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

/-- **Every acyclic set has weight at most 34.** -/
theorem weight_le (F : Finset (Fin 47)) (hF : IsAcyclicSet G F) :
    ∑ v ∈ F, wOf wts v.val ≤ M := by
  refine weight_le_of_root (prof_of_check [] [M] ordRoot kids ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) F hF
  intro k hk
  simp only [kids, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact prof0
  · exact prof1
  · exact prof2
  · exact prof3
  · exact prof4

theorem lower : (∀ k x, IsFracArborization G k x → (71 / 34 : ℝ) ≤ k) ∧
    (∀ k φ, IsMeasureArborization G k φ → (71 / 34 : ℝ) ≤ k) := by
  have := lower_bounds (n := 47) (E := edges) (W := wts) (N := 71) (M := 34) (by norm_num)
    (by norm_num) (by decide +kernel) weight_le
  norm_num at this ⊢
  exact this

theorem le_fracVertexArboricity : (71 / 34 : ℝ) ≤ fracVertexArboricity G :=
  Bkkp.le_fracVertexArboricity lower.1

theorem le_fracVertexArboricityBKKP : (71 / 34 : ℝ) ≤ fracVertexArboricityBKKP G :=
  Bkkp.le_fracVertexArboricityBKKP lower.2

theorem fracVertexArboricity_le : fracVertexArboricity G ≤ 71 / 34 := by
  have := vaf_le_of_cover (n := 47) (E := edges) cover coverD coverT (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : ((coverT : ℝ) / coverD) = 71 / 34 := by norm_num [coverT, coverD]
  rw [e] at this; exact this

/-- **`va_f(N47) = 71/34`.** -/
theorem fracVertexArboricity_eq : fracVertexArboricity G = 71 / 34 :=
  le_antisymm fracVertexArboricity_le le_fracVertexArboricity

end Bkkp.Pl.N47
