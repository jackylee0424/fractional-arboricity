import PlanarBkkp.Lower
import PlanarBkkp.Conj
import PlanarBkkp.N25Data

/-!
# The 25-vertex planar graph with `va_f = 27/13 > 2` (Milestone 1)

`N25.G = gOf 25 edges` is the graph of
`planar/witnesses/vaf-gt2-n25.json` (edge list and weights copied in
`N25Data.lean`; sha256 in its header): an edge `uv` (`0 1`) with two gadgets glued on it, NPPZ's
`W` (inner vertices `2 … 9`) and the reconstructed Albertson–Berman gadget `R` (inner vertices
`10 … 24`). Weights: `2` on `u, v`, `1` elsewhere (total 27).

* `planar`: the integer drawing `pos`, checked by the kernel.
* `prof0`, `prof1`: the profiles of the two gadgets (pruned enumeration with cycle
  certificates): `R` has `(Z, U, V, C) = (8, 7, 7, 7)`, `W` has `(5, 4, 4, 2)`.
* `weight_le`: the host `{u, v}` with the two profiles: every acyclic set has weight `≤ 13`.
* `fracVertexArboricity_eq`: `va_f = 27/13`, the upper bound from an explicit cover by 25
  forests (denominator 3198).
-/

namespace Bkkp.Pl.N25

open Bkkp

/-- The witness graph. -/
abbrev G : SimpleGraph (Fin 25) := gOf 25 edges

theorem planar : IsPlanar G := gOf_planar (Q := pos) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prof0 : ProfOK 25 edges wts (ord0.map Prod.fst) [0, 1] tab0 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

theorem prof1 : ProfOK 25 edges wts (ord1.map Prod.fst) [0, 1] tab1 :=
  prof_base _ _ _ (by decide +kernel) (by decide +kernel)

/-- **Every acyclic set has weight at most 13.** -/
theorem weight_le (F : Finset (Fin 25)) (hF : IsAcyclicSet G F) :
    ∑ v ∈ F, wOf wts v.val ≤ M := by
  refine weight_le_of_root (prof_of_check [] [M] ordRoot kids ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) F hF
  intro k hk
  simp only [kids, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl
  · exact prof0
  · exact prof1

theorem lower : (∀ k x, IsFracArborization G k x → (27 / 13 : ℝ) ≤ k) ∧
    (∀ k φ, IsMeasureArborization G k φ → (27 / 13 : ℝ) ≤ k) := by
  have := lower_bounds (n := 25) (E := edges) (W := wts) (N := 27) (M := 13) (by norm_num)
    (by norm_num) (by decide +kernel) weight_le
  norm_num at this ⊢
  exact this

theorem le_fracVertexArboricity : (27 / 13 : ℝ) ≤ fracVertexArboricity G :=
  Bkkp.le_fracVertexArboricity lower.1

theorem le_fracVertexArboricityBKKP : (27 / 13 : ℝ) ≤ fracVertexArboricityBKKP G :=
  Bkkp.le_fracVertexArboricityBKKP lower.2

theorem fracVertexArboricity_le : fracVertexArboricity G ≤ 27 / 13 := by
  have := vaf_le_of_cover (n := 25) (E := edges) cover coverD coverT (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : ((coverT : ℝ) / coverD) = 27 / 13 := by norm_num [coverT, coverD]
  rw [e] at this; exact this

/-- **`va_f(N25) = 27/13`.** -/
theorem fracVertexArboricity_eq : fracVertexArboricity G = 27 / 13 :=
  le_antisymm fracVertexArboricity_le le_fracVertexArboricity

end Bkkp.Pl.N25
