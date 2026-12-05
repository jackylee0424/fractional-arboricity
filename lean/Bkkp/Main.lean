import Bkkp.W12
import Bkkp.W16

/-!
# BKKP Conjecture 1.2 is false

The 12-vertex bipartite planar quadrangulation `W12.G` (witness `cand-005-n12`) has
`va_f ≥ 37/23 > 8/5` (both definitions of `va_f`). The second witness, the 16-vertex
quadrangulation `W16.G` (`cand-001-n16`), has `va_f ≥ 18/11 > 8/5`.
-/

namespace Bkkp

theorem bkkp_conjecture_false : ¬ BKKPConjecture := by
  intro h
  have := h (Fin 12) W12.G W12.cliqueFree W12.planar
  have := W12.le_fracVertexArboricity
  linarith

theorem bkkp_conjecture_bkkp_false : ¬ BKKPConjectureBKKP := by
  intro h
  have := h (Fin 12) W12.G W12.cliqueFree W12.planar
  have := W12.le_fracVertexArboricityBKKP
  linarith

theorem bkkp_conjecture_attained_false : ¬ BKKPConjectureAttained := by
  intro h
  obtain ⟨x, hx⟩ := h (Fin 12) W12.G W12.cliqueFree W12.planar
  have := W12.le_of_fracArborization hx
  linarith

/-- The same refutation from the second witness (16 vertices). -/
theorem bkkp_conjecture_false' : ¬ BKKPConjecture := by
  intro h
  have := h (Fin 16) W16.G W16.cliqueFree W16.planar
  have := W16.le_fracVertexArboricity
  linarith

end Bkkp
