import SupBkkp.Duality

/-!
# Every bipartite graph has `va_f ≤ 2`

The two colour classes are independent sets, hence induce forests, so giving each weight 1 is
a fractional 2-arborization (LP form). For the measure form, colour class 0 gets `[0, 1]` and
colour class 1 gets `[1, 2]`; for every `α ≠ 1` the vertices containing `α` are monochromatic.
-/

namespace Bkkp.Sup

open Finset MeasureTheory

variable {V : Type*}

/-- A vertex set with no edges inside induces a forest. -/
lemma isAcyclic_induce_of_indep {G : SimpleGraph V} {S : Set V}
    (h : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) : (G.induce S).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact SimpleGraph.Walk.IsCycle.not_of_nil hc
  | @cons _ w _ ha _ => exact h v.1 v.2 w.1 w.2 ha

/-- **Upper bound, LP form**: a 2-colourable graph has `va_f ≤ 2`. -/
theorem fracVertexArboricity_le_two [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : fracVertexArboricity G ≤ 2 := by
  obtain ⟨c⟩ := hG
  let A : Finset V := univ.filter fun v => c v = 0
  let B : Finset V := univ.filter fun v => c v = 1
  let x : Finset V → ℝ := fun F => (if F = A then 1 else 0) + (if F = B then 1 else 0)
  have hindep : ∀ (i : Fin 2), IsAcyclicSet G (univ.filter fun v => c v = i) := by
    intro i
    refine isAcyclic_induce_of_indep fun u hu v hv huv => ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu hv
    exact c.valid huv (hu.trans hv.symm)
  have hx : IsFracArborization G 2 x := by
    refine ⟨fun F => by positivity, fun F hF => ?_, ?_, fun v => ?_⟩
    · by_cases hA : F = A
      · rw [hA]; exact hindep 0
      · by_cases hB : F = B
        · rw [hB]; exact hindep 1
        · simp [x, hA, hB] at hF
    · simp only [x, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      norm_num
    · simp only [x, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
      have h2 : c v = 0 ∨ c v = 1 := (Fin.exists_fin_two (p := fun i => c v = i)).mp ⟨c v, rfl⟩
      rcases h2 with h | h
      · have : v ∈ A := by simp [A, h]
        simp only [this, if_true]
        split_ifs <;> norm_num
      · have : v ∈ B := by simp [B, h]
        simp only [this, if_true]
        split_ifs <;> norm_num
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx⟩
  rintro k ⟨y, hy⟩
  exact (sum_nonneg fun F _ => hy.1 F).trans hy.2.2.1

/-- **Upper bound, measure form**: a 2-colourable graph has `va_f ≤ 2` in BKKP's sense too. -/
theorem fracVertexArboricityBKKP_le_two [Fintype V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : fracVertexArboricityBKKP G ≤ 2 := by
  classical
  obtain ⟨c⟩ := hG
  let φ : V → Set ℝ := fun v => if c v = 0 then Set.Icc 0 1 else Set.Icc 1 2
  have hφ : IsMeasureArborization G 2 φ := by
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · simp only [φ]; split_ifs <;> exact measurableSet_Icc
    · simp only [φ]; split_ifs
      · exact Set.Icc_subset_Icc le_rfl (by norm_num)
      · exact Set.Icc_subset_Icc (by norm_num) le_rfl
    · simp only [φ]; split_ifs <;> (simp [Real.volume_Icc]; try norm_num)
    · have hae : ∀ᵐ α : ℝ, α ≠ 1 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with α hα
      refine isAcyclic_induce_of_indep fun u hu v hv huv => ?_
      simp only [Set.mem_setOf_eq, φ] at hu hv
      have hne := c.valid huv
      split_ifs at hu hv with h1 h2 h2
      · exact hne (h1.trans h2.symm)
      · exact hα (le_antisymm hu.2 hv.1)
      · exact hα (le_antisymm hv.2 hu.1)
      · have e1 : c u = 1 := by
          rcases (Fin.exists_fin_two (p := fun i => c u = i)).mp ⟨c u, rfl⟩ with h | h
          · exact absurd h h1
          · exact h
        have e2 : c v = 1 := by
          rcases (Fin.exists_fin_two (p := fun i => c v = i)).mp ⟨c v, rfl⟩ with h | h
          · exact absurd h h2
          · exact h
        exact hne (e1.trans e2.symm)
  by_cases hb : BddBelow {k : ℝ | ∃ φ, IsMeasureArborization G k φ}
  · exact csInf_le hb ⟨φ, hφ⟩
  · unfold fracVertexArboricityBKKP
    rw [Real.sInf_of_not_bddBelow hb]
    norm_num

end Bkkp.Sup
