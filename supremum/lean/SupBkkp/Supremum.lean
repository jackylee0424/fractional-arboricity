import SupBkkp.Weight
import SupBkkp.Upper

/-!
# `sup va_f = 2` over bipartite graphs

* Upper bound: `fracVertexArboricity_le_two` (`Upper.lean`).
* Lower bound: `G(D,D)` has `va_f ≥ (2D+1) D / ((D+1) D + D) = 2 - 3/(D+2)` (`famGraph_lower`
  with `k = D`), which exceeds `2 - ε` once `D > 3/ε`.

The planar version is in `Main.lean` (it adds `IsPlanar (famGraph D k)` from `Drawing.lean`).
-/

namespace Bkkp.Sup

/-- With `k = D`: `2 - ε < (2D+1) D / ((D+1) D + D)` as soon as `3/ε < D`. -/
lemma two_sub_lt (ε : ℝ) (hε : 0 < ε) (D : ℕ) (hD : 3 / ε < D) :
    2 - ε < ((2 * D + 1) * D : ℝ) / ((D + 1) * D + D) := by
  have hD0 : (0 : ℝ) < D := lt_trans (by positivity) hD
  have h3 : 3 < ε * D := by rwa [div_lt_iff₀ hε, mul_comm] at hD
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos hε hD0, mul_pos (mul_pos hε hD0) hD0]

/-- For every `ε > 0` some member `G(D,D)` of the family has `va_f > 2 - ε` (both forms). -/
theorem exists_famGraph_gt (ε : ℝ) (hε : 0 < ε) :
    ∃ D, 1 ≤ D ∧ 2 - ε < fracVertexArboricity (famGraph D D) ∧
      2 - ε < fracVertexArboricityBKKP (famGraph D D) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (3 / ε)
  have hD1 : 1 ≤ D := by
    have : (0 : ℝ) < D := lt_trans (by positivity) hD
    exact_mod_cast this
  exact ⟨D, hD1, (two_sub_lt ε hε D hD).trans_le (famGraph_lower D D hD1 hD1).1,
    (two_sub_lt ε hε D hD).trans_le (famGraph_lower_BKKP D D hD1 hD1).1⟩

/-- **The values of `va_f` (LP form) on finite bipartite graphs.** -/
def bipartiteValues : Set ℝ :=
  {r | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    G.Colorable 2 ∧ r = fracVertexArboricity G}

/-- **The values of `va_f` (measure form) on finite bipartite graphs.** -/
def bipartiteValuesBKKP : Set ℝ :=
  {r | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.Colorable 2 ∧ r = fracVertexArboricityBKKP G}

/-- **Milestone 2 (LP form).** `sup { va_f(G) : G finite bipartite } = 2`. -/
theorem isLUB_bipartiteValues : IsLUB bipartiteValues 2 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro r ⟨V, _, _, G, hG, rfl⟩
    exact fracVertexArboricity_le_two hG
  · by_contra h
    push Not at h
    obtain ⟨D, hD1, hgt, -⟩ := exists_famGraph_gt (2 - b) (by linarith)
    have := hb ⟨_, inferInstance, inferInstance, famGraph D D, tgraph_colorable _ _, rfl⟩
    linarith

/-- **Milestone 2 (measure form).** -/
theorem isLUB_bipartiteValuesBKKP : IsLUB bipartiteValuesBKKP 2 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro r ⟨V, _, G, hG, rfl⟩
    exact fracVertexArboricityBKKP_le_two hG
  · by_contra h
    push Not at h
    obtain ⟨D, hD1, -, hgt⟩ := exists_famGraph_gt (2 - b) (by linarith)
    have := hb ⟨_, inferInstance, famGraph D D, tgraph_colorable _ _, rfl⟩
    linarith

theorem sSup_bipartiteValues : sSup bipartiteValues = 2 :=
  isLUB_bipartiteValues.csSup_eq ⟨_, ⟨_, inferInstance, inferInstance, famGraph 1 1,
    tgraph_colorable _ _, rfl⟩⟩

theorem sSup_bipartiteValuesBKKP : sSup bipartiteValuesBKKP = 2 :=
  isLUB_bipartiteValuesBKKP.csSup_eq ⟨_, ⟨_, inferInstance, famGraph 1 1,
    tgraph_colorable _ _, rfl⟩⟩

end Bkkp.Sup
