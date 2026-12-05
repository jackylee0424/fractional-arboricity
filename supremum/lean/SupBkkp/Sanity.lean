import SupBkkp.Family

/-!
# Sanity checks on the definition of `G(D,k)`

* `card_TV`: `G(D,k)` (`= tgraph k (D-1)`) has `2 + 2k + 2k² + … + 2k^(D-1) + k^D` vertices,
  as in `supremum/PROOF.md` ("Construction").
* Kernel-checked vertex and edge counts of small members, to compare with the referee's
  independent construction (`supremum/referee_check.py`, table in `supremum/REVIEW.md`:
  `(D,k) = (2,2): 10 vertices, 16 edges; (2,3): 17, 30; (3,2): 22, 40`).
-/

namespace Bkkp.Sup

open Finset

lemma card_Gd (k : ℕ) : ∀ j, Fintype.card (Gd k j) = 2 * ∑ h ∈ range j, k ^ (h + 1) + k ^ (j + 1)
  | 0 => by
      show Fintype.card (Fin k) = _
      simp
  | j + 1 => by
      have e : Fintype.card (Gd k (j + 1)) = k * (2 + Fintype.card (Gd k j)) := by
        show Fintype.card (Fin k × (Bool ⊕ Gd k j)) = _
        simp [Fintype.card_prod, Fintype.card_sum]
      have hs : ∑ h ∈ range j, k ^ (h + 1 + 1) = k * ∑ h ∈ range j, k ^ (h + 1) := by
        rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
      rw [e, card_Gd k j, sum_range_succ', hs]
      ring

/-- `|V(G(D,k))| = 2 + 2 Σ_{h=1}^{D-1} k^h + k^D` (with `D = j + 1`). -/
theorem card_TV (k j : ℕ) :
    Fintype.card (TV k j) = 2 + 2 * ∑ h ∈ range j, k ^ (h + 1) + k ^ (j + 1) := by
  rw [Fintype.card_sum, card_Gd]; simp; ring

example : Fintype.card (TV 2 1) = 10 := by decide +kernel
example : (tgraph 2 1).edgeFinset.card = 16 := by decide +kernel
example : Fintype.card (TV 3 1) = 17 := by decide +kernel
example : (tgraph 3 1).edgeFinset.card = 30 := by decide +kernel
example : Fintype.card (TV 2 2) = 22 := by decide +kernel
example : (tgraph 2 2).edgeFinset.card = 40 := by decide +kernel

end Bkkp.Sup
