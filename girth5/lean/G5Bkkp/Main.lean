import G5Bkkp.G7
import G5Bkkp.Conj13
import G5Bkkp.Drawing

/-!
# BKKP Conjecture 1.3 is false

The witness is `G7.G79`, the graph of `girth5/witnesses/G7.json`
(79 vertices, 126 edges, 7 copies of the block B11 between two hubs): planar (`G7.planar`),
girth at least 5 (`G7.five_le_egirth`), and `va_f ≥ 173/121 > 10/7` (`G7.lower`) in both forms.
`173 · 7 = 1211 > 1210 = 10 · 121`.

The family (`Family.lean`, `Drawing.lean`): every `G_k` is planar with girth at least 5, and
for `k ≥ 3`, `va_f(G_k) ≥ (26k - 9)/(18k - 5)` (`Gk_spec`), which exceeds `10/7` iff `k ≥ 7`
and tends to `13/9`; so `va_f` takes values above every `c < 13/9` on planar graphs of girth
at least 5 (`exists_planar_girth5_gt`).
-/

namespace Bkkp

open G5 G5.G7

theorem bkkp_conjecture13_false : ¬ BKKPConjecture13 := fun h => by
  have h1 := h (Fin 79) G79 planar five_le_egirth
  have h2 := G7.le_fracVertexArboricity
  linarith

theorem bkkp_conjecture13_bkkp_false : ¬ BKKPConjecture13BKKP := fun h => by
  have h1 := h (Fin 79) G79 planar five_le_egirth
  have h2 := G7.le_fracVertexArboricityBKKP
  linarith

theorem bkkp_conjecture13_attained_false : ¬ BKKPConjecture13Attained := fun h => by
  obtain ⟨x, hx⟩ := h (Fin 79) G79 planar five_le_egirth
  have := lower.1 _ x hx
  linarith

theorem bkkp_conjecture13_girth_false : ¬ BKKPConjecture13Girth := fun h => by
  have hc : ¬ G79.IsAcyclic := fun hac => by
    have hU : IsAcyclicSet G79 Finset.univ :=
      hac.comap (SimpleGraph.Embedding.induce (G := G79) _).toHom
        (SimpleGraph.Embedding.induce (G := G79) _).injective
    have := weight_le Finset.univ hU
    rw [total] at this
    norm_num at this
  have hg : 5 ≤ G79.girth := by
    rcases (five_le_egirth_iff_girth G79).1 five_le_egirth with h' | h'
    · exact absurd h' hc
    · exact h'
  have h1 := h (Fin 79) G79 planar hg
  have h2 := G7.le_fracVertexArboricity
  linarith

/-! ## The family -/

theorem Gk_spec (k : ℕ) (hk : 3 ≤ k) :
    IsPlanar (Gk k) ∧ 5 ≤ (Gk k).egirth ∧
      (26 * k - 9 : ℝ) / (18 * k - 5) ≤ fracVertexArboricity (Gk k) ∧
      (26 * k - 9 : ℝ) / (18 * k - 5) ≤ fracVertexArboricityBKKP (Gk k) :=
  ⟨planar_Gk k, G5.five_le_egirth k, le_fracVertexArboricity_Gk k hk,
    le_fracVertexArboricityBKKP_Gk k hk⟩

/-- **`sup va_f ≥ 13/9` over planar graphs of girth at least 5**: every `c < 13/9` is exceeded
(both forms of `va_f`). -/
theorem exists_planar_girth5_gt (c : ℝ) (hc : c < 13 / 9) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      IsPlanar G ∧ 5 ≤ G.egirth ∧ c < fracVertexArboricity G ∧ c < fracVertexArboricityBKKP G := by
  set ε : ℝ := 13 / 9 - c
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  set k := max 3 n
  have hk : 3 ≤ k := le_max_left _ _
  have hkn : (n : ℝ) ≤ k := by exact_mod_cast le_max_right 3 n
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hke : 2 < ε * k := by
    have := (div_lt_iff₀ hε).1 (hn.trans_le hkn)
    linarith
  have hlt : c < (26 * k - 9 : ℝ) / (18 * k - 5) := by
    rw [lt_div_iff₀ (by linarith)]
    have : c = 13 / 9 - ε := by simp only [ε]; ring
    rw [this]
    nlinarith
  obtain ⟨h1, h2, h3, h4⟩ := Gk_spec k hk
  exact ⟨GV k, inferInstance, inferInstance, Gk k, h1, h2, hlt.trans_le h3, hlt.trans_le h4⟩

end Bkkp
