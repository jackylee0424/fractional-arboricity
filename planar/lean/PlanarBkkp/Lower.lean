import PlanarBkkp.CheckSound
import PlanarBkkp.Duality

/-!
# From a weight bound to bounds on `va_f`, for graphs given by edge lists

* `lower_bounds`: if every acyclic set has weight `≤ M` and the total weight is `N`, then every
  fractional `k`-arborization (LP form or BKKP's measure form) has `k ≥ N / M` (weak duality,
  `Duality.lean`).
* `vaf_le_of_cover`: a checked forest cover of value `T / D` gives `va_f ≤ T / D`.
-/

namespace Bkkp.Pl

open Finset

theorem sumLt_eq (f : Nat → Nat) : ∀ n, sumLt f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [sumLt, Finset.sum_range_succ, sumLt_eq f n, Nat.add_eq, Nat.add_comm]

theorem sum_fin_eq_sumLt (n : Nat) (W : List Nat) :
    ∑ v : Fin n, wOf W v.val = sumLt (wOf W) n := by
  rw [sumLt_eq, Fin.sum_univ_eq_sum_range (fun i => wOf W i) n]

/-- **Weak duality for an edge-list graph**: `va_f ≥ N / M` in both forms. -/
theorem lower_bounds {n : Nat} {E : List (Nat × Nat)} {W : List Nat} {N M : Nat}
    (hM : 0 < M) (hN : 0 < N) (htot : sumLt (wOf W) n = N)
    (h : ∀ F, IsAcyclicSet (gOf n E) F → ∑ v ∈ F, wOf W v.val ≤ M) :
    (∀ k x, IsFracArborization (gOf n E) k x → (N : ℝ) / M ≤ k) ∧
    (∀ k φ, IsMeasureArborization (gOf n E) k φ → (N : ℝ) / M ≤ k) := by
  set y : Fin n → ℝ := fun v => (wOf W v.val : ℝ)
  have hy : ∀ v, 0 ≤ y v := fun v => by positivity
  have hM' : ∀ F : Finset (Fin n), IsAcyclicSet (gOf n E) F → ∑ v ∈ F, y v ≤ (M : ℝ) := by
    intro F hF; have := h F hF; simp only [y]; exact_mod_cast this
  have hsum : ∑ v, y v = (N : ℝ) := by
    simp only [y]; rw [← Nat.cast_sum, sum_fin_eq_sumLt, htot]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · intro k x hx
    have := sum_le_of_fracArborization hy hMpos.le hM' hx
    rw [hsum] at this
    rw [div_le_iff₀ hMpos]; exact this
  · intro k φ hφ
    have := sum_le_of_measureArborization hy hMpos.le hM' (by rw [hsum]; exact_mod_cast hN) hφ
    rw [hsum] at this
    rw [div_le_iff₀ hMpos]; exact this

/-- **An explicit fractional arborization** bounds `va_f` from above. -/
theorem vaf_le_of_cover {n : Nat} [NeZero n] {E : List (Nat × Nat)} (L : List (List Nat × Nat))
    (D T : Nat) (hD : 0 < D) (hok : forestsOk n E L = true)
    (hT : (L.map fun p => p.2).sum = T)
    (hcov : allLt (fun v => Nat.ble D (covAt L v)) n = true) :
    fracVertexArboricity (gOf n E) ≤ (T : ℝ) / D := by
  obtain ⟨x, hx⟩ := isFracArborization_of_forests L D T hD hok hT hcov
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx⟩
  rintro k ⟨x', hx'⟩
  exact le_trans (Finset.sum_nonneg fun F _ => hx'.1 F) hx'.2.2.1

/-- A piece without sub-pieces. -/
theorem prof_base {n : Nat} {E : List (Nat × Nat)} {W : List Nat} (terms tab : List Nat)
    (o : List (Nat × List (List Nat))) (hcyc : orderCyc n E o = true)
    (hen : enum1 W [] tab terms o terms [] = true) :
    ProfOK n E W (o.map Prod.fst) terms tab := by
  have := prof_of_check (n := n) (E := E) (W := W) (kids := []) terms tab o (by simp) rfl hcyc hen
  simpa using this

end Bkkp.Pl
