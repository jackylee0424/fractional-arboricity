import SupBkkp.Supremum
import SupBkkp.Drawing
import SupBkkp.Sanity

/-!
# `sup va_f = 2` over bipartite planar graphs

Main results (`supremum/PROOF.md`, refereed in `supremum/REVIEW.md`):

* `famGraph_spec`: for all `D, k ≥ 1`, `G(D,k)` is bipartite and planar, and
  `va_f(G(D,k)) ≥ (2D+1) k / ((D+1) k + D) ≥ 1 / ((D+1)/(2D+1) + D/k)`
  (both forms of `va_f`);
* `exists_bipartite_planar_gt`: for every `ε > 0` there is a finite bipartite planar graph with
  `va_f > 2 - ε` (both forms);
* `isLUB_bipartitePlanarValues`, `sSup_bipartitePlanarValues`: the supremum of `va_f` over
  finite bipartite planar graphs is exactly `2` (both forms);
* `no_bound_below_two`: no constant `c < 2` bounds `va_f` on triangle-free planar graphs
  (in particular not `8/5`, BKKP Conjecture 1.2).
-/

namespace Bkkp.Sup

/-- **Every member `G(D,k)` of the family**: bipartite, planar, and the lower bound. -/
theorem famGraph_spec (D k : ℕ) (hD : 1 ≤ D) (hk : 1 ≤ k) :
    (famGraph D k).Colorable 2 ∧ IsPlanar (famGraph D k) ∧
    ((2 * D + 1) * k : ℝ) / ((D + 1) * k + D) ≤ fracVertexArboricity (famGraph D k) ∧
    1 / (((D : ℝ) + 1) / (2 * D + 1) + D / k) ≤ fracVertexArboricity (famGraph D k) ∧
    ((2 * D + 1) * k : ℝ) / ((D + 1) * k + D) ≤ fracVertexArboricityBKKP (famGraph D k) ∧
    1 / (((D : ℝ) + 1) / (2 * D + 1) + D / k) ≤ fracVertexArboricityBKKP (famGraph D k) :=
  ⟨tgraph_colorable _ _, famGraph_planar D k hk, (famGraph_lower D k hD hk).1,
    (famGraph_lower D k hD hk).2, (famGraph_lower_BKKP D k hD hk).1,
    (famGraph_lower_BKKP D k hD hk).2⟩

/-- **Main theorem.** For every `ε > 0` there is a finite bipartite planar graph with
fractional vertex-arboricity greater than `2 - ε` (in both the LP form and BKKP's measure
form). The graph is `G(D,D)` for any integer `D > 3/ε`. -/
theorem exists_bipartite_planar_gt (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Colorable 2 ∧ IsPlanar G ∧ 2 - ε < fracVertexArboricity G ∧
        2 - ε < fracVertexArboricityBKKP G := by
  obtain ⟨D, hD1, h1, h2⟩ := exists_famGraph_gt ε hε
  exact ⟨_, inferInstance, inferInstance, famGraph D D, tgraph_colorable _ _,
    famGraph_planar D D hD1, h1, h2⟩

/-- The values of `va_f` (LP form) on finite bipartite planar graphs. -/
def bipartitePlanarValues : Set ℝ :=
  {r | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    G.Colorable 2 ∧ IsPlanar G ∧ r = fracVertexArboricity G}

/-- The values of `va_f` (measure form) on finite bipartite planar graphs. -/
def bipartitePlanarValuesBKKP : Set ℝ :=
  {r | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.Colorable 2 ∧ IsPlanar G ∧ r = fracVertexArboricityBKKP G}

/-- **`sup { va_f(G) : G finite bipartite planar } = 2`** (LP form), as a least upper bound. -/
theorem isLUB_bipartitePlanarValues : IsLUB bipartitePlanarValues 2 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro r ⟨V, _, _, G, hG, -, rfl⟩
    exact fracVertexArboricity_le_two hG
  · by_contra h
    push Not at h
    obtain ⟨D, hD1, hgt, -⟩ := exists_famGraph_gt (2 - b) (by linarith)
    have := hb ⟨_, inferInstance, inferInstance, famGraph D D, tgraph_colorable _ _,
      famGraph_planar D D hD1, rfl⟩
    linarith

/-- The same for BKKP's measure-theoretic definition. -/
theorem isLUB_bipartitePlanarValuesBKKP : IsLUB bipartitePlanarValuesBKKP 2 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro r ⟨V, _, G, hG, -, rfl⟩
    exact fracVertexArboricityBKKP_le_two hG
  · by_contra h
    push Not at h
    obtain ⟨D, hD1, -, hgt⟩ := exists_famGraph_gt (2 - b) (by linarith)
    have := hb ⟨_, inferInstance, famGraph D D, tgraph_colorable _ _,
      famGraph_planar D D hD1, rfl⟩
    linarith

theorem sSup_bipartitePlanarValues : sSup bipartitePlanarValues = 2 :=
  isLUB_bipartitePlanarValues.csSup_eq ⟨_, ⟨_, inferInstance, inferInstance, famGraph 1 1,
    tgraph_colorable _ _, famGraph_planar 1 1 le_rfl, rfl⟩⟩

theorem sSup_bipartitePlanarValuesBKKP : sSup bipartitePlanarValuesBKKP = 2 :=
  isLUB_bipartitePlanarValuesBKKP.csSup_eq ⟨_, ⟨_, inferInstance, famGraph 1 1,
    tgraph_colorable _ _, famGraph_planar 1 1 le_rfl, rfl⟩⟩

/-- **No constant below 2 bounds `va_f` on triangle-free planar graphs** (LP form and measure
form). With `c = 8/5` this refutes BKKP Conjecture 1.2 again, by an infinite family. -/
theorem no_bound_below_two (c : ℝ) (hc : c < 2) :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        G.CliqueFree 3 → IsPlanar G → fracVertexArboricity G ≤ c) ∧
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.CliqueFree 3 → IsPlanar G → fracVertexArboricityBKKP G ≤ c) := by
  obtain ⟨D, hD1, h1, h2⟩ := exists_famGraph_gt (2 - c) (by linarith)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h _ (famGraph D D) (tgraph_cliqueFree _ _) (famGraph_planar D D hD1)
    linarith
  · have := h _ (famGraph D D) (tgraph_cliqueFree _ _) (famGraph_planar D D hD1)
    linarith

/-- **A concrete member with `va_f > 1.7`**: `G(3,26)` (18,982 vertices) is bipartite and
planar with `va_f ≥ 182/107 > 1.7` (both forms). It is the smallest member of the family for
which the proved bound exceeds `1.7`. -/
theorem famGraph_3_26 :
    Fintype.card (TV 26 2) = 18982 ∧ (famGraph 3 26).Colorable 2 ∧ IsPlanar (famGraph 3 26) ∧
      17 / 10 < fracVertexArboricity (famGraph 3 26) ∧
      17 / 10 < fracVertexArboricityBKKP (famGraph 3 26) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := famGraph_spec 3 26 (by norm_num) (by norm_num)
  refine ⟨by rw [card_TV]; decide, h1, h2, lt_of_lt_of_le ?_ h3, lt_of_lt_of_le ?_ h5⟩ <;>
    norm_num

/-- **The smallest member beating BKKP's `8/5`** by the proved bound: `G(2,17)` (325
vertices), `va_f ≥ 85/53 > 8/5`. -/
theorem famGraph_2_17 :
    Fintype.card (TV 17 1) = 325 ∧ (famGraph 2 17).Colorable 2 ∧ IsPlanar (famGraph 2 17) ∧
      8 / 5 < fracVertexArboricity (famGraph 2 17) ∧
      8 / 5 < fracVertexArboricityBKKP (famGraph 2 17) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := famGraph_spec 2 17 (by norm_num) (by norm_num)
  refine ⟨by rw [card_TV]; decide, h1, h2, lt_of_lt_of_le ?_ h3, lt_of_lt_of_le ?_ h5⟩ <;>
    norm_num

/-- In particular BKKP Conjecture 1.2 (`Statement.lean`) is false, in both forms. -/
theorem bkkp_conjecture_false : ¬ BKKPConjecture ∧ ¬ BKKPConjectureBKKP :=
  no_bound_below_two (8 / 5) (by norm_num)

end Bkkp.Sup
