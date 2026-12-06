import PlanarBkkp.N25
import PlanarBkkp.N35
import PlanarBkkp.N59
import PlanarBkkp.N47
import PlanarBkkp.Family

/-!
# Milestones 1 and 2: BKKP Conjecture 1.1 is false (25 vertices); two planar records

* `bkkp_conjecture11_false` (and the measure and attainment forms): the 25-vertex planar graph
  `N25.G` has `va_f = 27/13 > 2`.
* `planar_record_n35`, `planar_record_n59`: planar graphs with `va_f = 25/12` and
  `va_f = 94/45`, both above `52/25` (Naserasr–Pham–Pujol–Zhou's value, the previous record);
  `planar_record_n47`: `va_f = 71/34`.
* Milestone 3 (`Family.lean`): `planarSupAtLeast_44_21`, `planarSupAtLeastBKKP_44_21`, the
  family statement `planar_family`, and the members `planar_family_one` (`G_1`, 355 vertices,
  `va_f ≥ 585/281 > 52/25`) and `planar_family_two` (`G_2`, 1066 vertices, `va_f ≥ 1773/848`).
-/

namespace Bkkp

open Pl

theorem bkkp_conjecture11_false : ¬ BKKPConjecture11 := by
  intro h
  have := h (Fin 25) N25.G N25.planar
  have := N25.le_fracVertexArboricity
  linarith

theorem bkkp_conjecture11_bkkp_false : ¬ BKKPConjecture11BKKP := by
  intro h
  have := h (Fin 25) N25.G N25.planar
  have := N25.le_fracVertexArboricityBKKP
  linarith

theorem bkkp_conjecture11_attained_false : ¬ BKKPConjecture11Attained := by
  intro h
  obtain ⟨x, hx⟩ := h (Fin 25) N25.G N25.planar
  have := N25.lower.1 2 x hx
  linarith

/-- **Milestone 1.** A planar graph on 25 vertices with `va_f = 27/13 > 2`. -/
theorem planar_n25 : IsPlanar N25.G ∧ fracVertexArboricity N25.G = 27 / 13 ∧
    (27 / 13 : ℝ) ≤ fracVertexArboricityBKKP N25.G ∧ (2 : ℝ) < 27 / 13 :=
  ⟨N25.planar, N25.fracVertexArboricity_eq, N25.le_fracVertexArboricityBKKP, by norm_num⟩

/-- **Milestone 2 (n = 35).** `va_f = 25/12 > 52/25`. -/
theorem planar_record_n35 : IsPlanar N35.G ∧ fracVertexArboricity N35.G = 25 / 12 ∧
    (25 / 12 : ℝ) ≤ fracVertexArboricityBKKP N35.G ∧ (52 / 25 : ℝ) < 25 / 12 :=
  ⟨N35.planar, N35.fracVertexArboricity_eq, N35.le_fracVertexArboricityBKKP, by norm_num⟩

/-- **Milestone 2 (n = 59).** `va_f = 94/45 > 52/25`. -/
theorem planar_record_n59 : IsPlanar N59.G ∧ fracVertexArboricity N59.G = 94 / 45 ∧
    (94 / 45 : ℝ) ≤ fracVertexArboricityBKKP N59.G ∧ (52 / 25 : ℝ) < 94 / 45 :=
  ⟨N59.planar, N59.fracVertexArboricity_eq, N59.le_fracVertexArboricityBKKP, by norm_num⟩

/-- **Milestone 2 (n = 47).** `va_f = 71/34 > 52/25`. -/
theorem planar_record_n47 : IsPlanar N47.G ∧ fracVertexArboricity N47.G = 71 / 34 ∧
    (71 / 34 : ℝ) ≤ fracVertexArboricityBKKP N47.G ∧ (52 / 25 : ℝ) < 71 / 34 :=
  ⟨N47.planar, N47.fracVertexArboricity_eq, N47.le_fracVertexArboricityBKKP, by norm_num⟩

end Bkkp
