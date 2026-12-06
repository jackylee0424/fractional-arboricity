import PlanarBkkp.Statement

/-!
# Weak duality: a weighting bounds `va_f` from below

If `y ≥ 0` and every acyclic set `F` has `y(F) ≤ M`, then every fractional `k`-arborization
has `y(V) ≤ k · M`, in both the LP form and BKKP's measure form:

* LP: `y(V) ≤ Σ_v y_v Σ_{F ∋ v} x_F = Σ_F x_F y(F) ≤ M Σ_F x_F ≤ M k`;
* measure: `y(V) = Σ_v y_v |φ v| = ∫₀ᵏ y({v : α ∈ φ v}) dα ≤ M k` (the integrand is at most
  `M` for almost every `α ∈ [0, k]` and vanishes outside).
-/

namespace Bkkp

open Finset MeasureTheory

variable {V : Type*}

theorem sum_le_of_fracArborization [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ F, IsAcyclicSet G F → ∑ v ∈ F, y v ≤ M)
    {k : ℝ} {x : Finset V → ℝ} (hx : IsFracArborization G k x) :
    ∑ v, y v ≤ k * M := by
  obtain ⟨hx0, hxac, hxk, hcov⟩ := hx
  calc ∑ v, y v
      ≤ ∑ v, y v * ∑ F ∈ univ.filter (fun F => v ∈ F), x F :=
        sum_le_sum fun v _ => le_mul_of_one_le_right (hy v) (hcov v)
    _ = ∑ F, x F * ∑ v ∈ F, y v := by
        simp_rw [sum_filter, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun F _ => ?_
        simp_rw [mul_ite, mul_zero]
        rw [← sum_filter]
        simp only [filter_mem_eq_inter, univ_inter]
        exact sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ F, x F * M := by
        refine sum_le_sum fun F _ => ?_
        by_cases h : x F = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hM F (hxac F h)) (hx0 F)
    _ = (∑ F, x F) * M := by rw [sum_mul]
    _ ≤ k * M := mul_le_mul_of_nonneg_right hxk hM0

/-- The LP is feasible (singletons), so `va_f` is an infimum over a nonempty set. -/
theorem fracArborization_exists [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ k x, IsFracArborization G k x := by
  refine ⟨Fintype.card V, fun F => if F.card = 1 then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro F; beta_reduce; split_ifs <;> norm_num
  · intro F hF
    beta_reduce at hF
    have h1 : F.card = 1 := by by_contra h; simp [h] at hF
    obtain ⟨a, rfl⟩ := card_eq_one.1 h1
    have : Subsingleton (({a} : Finset V) : Set V) := by
      rw [coe_singleton]; infer_instance
    exact SimpleGraph.IsAcyclic.of_subsingleton
  · beta_reduce
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter fun F : Finset V => F.card = 1) = univ.map ⟨fun v => {v},
        singleton_injective⟩ := by
      ext F; simp [card_eq_one, eq_comm]
    rw [this, card_map, card_univ]
  · intro v
    beta_reduce
    rw [← sum_filter, filter_filter]
    have : (univ.filter fun F : Finset V => v ∈ F ∧ F.card = 1) = {{v}} := by
      ext F; constructor
      · intro h
        simp only [mem_filter, mem_univ, true_and] at h
        obtain ⟨a, rfl⟩ := card_eq_one.1 h.2
        simp_all
      · intro h; simp_all
    rw [this]; simp

theorem le_fracVertexArboricity [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : ℝ}
    (h : ∀ k x, IsFracArborization G k x → c ≤ k) : c ≤ fracVertexArboricity G := by
  obtain ⟨k, x, hx⟩ := fracArborization_exists G
  exact le_csInf ⟨k, x, hx⟩ fun k ⟨x, hx⟩ => h k x hx

/-! ### BKKP's measure-theoretic form -/

theorem sum_le_of_measureArborization [Fintype V] {G : SimpleGraph V}
    {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ F : Finset V, IsAcyclicSet G F → ∑ v ∈ F, y v ≤ M)
    (hpos : 0 < ∑ v, y v)
    {k : ℝ} {φ : V → Set ℝ} (hφ : IsMeasureArborization G k φ) :
    ∑ v, y v ≤ k * M := by
  classical
  obtain ⟨hmeas, hsub, hvol, hac⟩ := hφ
  set Y : V → ENNReal := fun v => ENNReal.ofReal (y v)
  -- pointwise bound on the integrand
  have hpt : ∀ᵐ α ∂volume, ∑ v, (φ v).indicator (fun _ => Y v) α ≤
      (Set.Icc 0 k).indicator (fun _ => ENNReal.ofReal M) α := by
    filter_upwards [hac] with α hacα
    have hsum : ∑ v, (φ v).indicator (fun _ => Y v) α =
        ENNReal.ofReal (∑ v ∈ univ.filter (fun v => α ∈ φ v), y v) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hy v), sum_filter]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : α ∈ φ v <;> simp [h, Set.indicator, Y]
    rw [hsum]
    by_cases hα : α ∈ Set.Icc 0 k
    · rw [Set.indicator_of_mem hα]
      refine ENNReal.ofReal_le_ofReal (hM _ ?_)
      unfold IsAcyclicSet
      have hS : ((univ.filter fun v => α ∈ φ v : Finset V) : Set V) = {v | α ∈ φ v} := by
        ext; simp
      rw [hS]
      exact hacα
    · rw [Set.indicator_of_notMem hα]
      have : univ.filter (fun v => α ∈ φ v) = ∅ := by
        ext v; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h => hα (hsub v h)
      simp [this]
  have hint : ∑ v, Y v ≤ ENNReal.ofReal M * ENNReal.ofReal k := by
    calc ∑ v, Y v = ∑ v, Y v * volume (φ v) := by simp [hvol]
      _ = ∑ v, ∫⁻ α, (φ v).indicator (fun _ => Y v) α := by
          refine sum_congr rfl fun v _ => ?_
          rw [lintegral_indicator_const (hmeas v)]
      _ = ∫⁻ α, ∑ v, (φ v).indicator (fun _ => Y v) α := by
          rw [lintegral_finset_sum]
          exact fun v _ => measurable_const.indicator (hmeas v)
      _ ≤ ∫⁻ α, (Set.Icc 0 k).indicator (fun _ => ENNReal.ofReal M) α := lintegral_mono_ae hpt
      _ = ENNReal.ofReal M * ENNReal.ofReal k := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hy v), ← ENNReal.ofReal_mul hM0,
    ENNReal.ofReal_le_ofReal_iff'] at hint
  rcases hint with h | h
  · linarith
  · linarith

/-- BKKP's form is feasible too (disjoint open unit intervals, so every `α` meets at most one), so its infimum is over a nonempty
set. -/
theorem measureArborization_exists [Fintype V] (G : SimpleGraph V) :
    ∃ k φ, IsMeasureArborization G k φ := by
  classical
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, fun v => Set.Ioo ((e v : ℕ) : ℝ) ((e v : ℕ) + 1), ?_, ?_, ?_, ?_⟩
  · exact fun v => measurableSet_Ioo
  · intro v α ⟨h1, h2⟩
    have h3 : ((e v : ℕ) : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast (e v).isLt
    exact ⟨(Nat.cast_nonneg _).trans h1.le, h2.le.trans h3⟩
  · intro v; simp [Real.volume_Ioo]
  · refine Filter.Eventually.of_forall fun α => ?_
    have : Subsingleton {v | α ∈ Set.Ioo ((e v : ℕ) : ℝ) ((e v : ℕ) + 1)} := by
      constructor
      rintro ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩
      have h1 : (e a : ℕ) < (e b : ℕ) + 1 := by exact_mod_cast ha1.trans hb2
      have h2 : (e b : ℕ) < (e a : ℕ) + 1 := by exact_mod_cast hb1.trans ha2
      have : e a = e b := Fin.ext (by omega)
      exact Subtype.ext (e.injective this)
    exact SimpleGraph.IsAcyclic.of_subsingleton

theorem le_fracVertexArboricityBKKP [Fintype V] {G : SimpleGraph V} {c : ℝ}
    (h : ∀ k φ, IsMeasureArborization G k φ → c ≤ k) : c ≤ fracVertexArboricityBKKP G := by
  obtain ⟨k, φ, hφ⟩ := measureArborization_exists G
  exact le_csInf ⟨k, φ, hφ⟩ fun k ⟨φ, hφ⟩ => h k φ hφ

end Bkkp
