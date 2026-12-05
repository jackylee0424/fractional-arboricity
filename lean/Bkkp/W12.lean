import Bkkp.Planar
import Bkkp.Check
import Bkkp.Duality
import Bkkp.Forest

/-!
# The witness `cand-005-n12` (12 vertices, 20 edges)

Source: `witnesses/W12.json` (search name `cand-005-n12`)
(sha256 e8265152f3eb1e753cbe91944122b122f51bd8af3bb586174fa6205118e91432).
The edge list and the weights (times 23) are copied verbatim from that file; the colouring,
the drawing and the cycle list are certificate data from `gen/gen_instance.py`, re-checked here
by the kernel.
-/

namespace Bkkp.W12

/-- The edges, as in the JSON file. -/
def edges : List (Fin 12 × Fin 12) :=
  [(0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (0, 5), (1, 5), (4, 6), (5, 6), (4, 7),
   (5, 7), (6, 8), (7, 8), (6, 9), (7, 9), (6, 10), (7, 10), (9, 11), (10, 11)]

/-- The graph. -/
def G : SimpleGraph (Fin 12) := graphOf edges

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel (graphOf edges).Adj)

/-- The weights times 23 (the JSON weights are `4/23, 4/23, 2/23, …`). -/
def w : Fin 12 → ℕ := ![4, 4, 2, 2, 4, 4, 5, 5, 2, 2, 2, 1]

/-- The weights. -/
noncomputable def y (v : Fin 12) : ℝ := (w v : ℝ) / 23

theorem card_edges : G.edgeFinset.card = 20 := by decide +kernel

/-! ### Triangle-free (bipartite) -/

def colour : Fin 12 → Bool :=
  ![false, false, true, true, true, true, false, false, true, true, true, false]

theorem colour_ok : ∀ u v, G.Adj u v → colour u ≠ colour v := by decide +kernel

theorem cliqueFree : G.CliqueFree 3 := cliqueFree_of_colouring G colour colour_ok

/-! ### Planar -/

/-- Integer coordinates of a straight-line plane drawing. -/
def pos : Fin 12 → ℤ × ℤ :=
  ![(-1, 2), (178, 20), (198, 1), (181, 11), (151, 29), (98, 101), (48, 41), (131, 62),
    (128, 51), (100, 69), (102, 88), (100, 78)]

theorem pos_inj : Function.Injective pos := by
  intro a b h; revert a b h; decide +kernel

theorem pos_gen : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → orientZ (pos a) (pos b) (pos c) ≠ 0 := by
  decide +kernel

theorem pos_sep : ∀ u v x y, G.Adj u v → G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    (0 < orientZ (pos u) (pos v) (pos x) ∧ 0 < orientZ (pos u) (pos v) (pos y)) ∨
    (orientZ (pos u) (pos v) (pos x) < 0 ∧ orientZ (pos u) (pos v) (pos y) < 0) ∨
    (0 < orientZ (pos x) (pos y) (pos u) ∧ 0 < orientZ (pos x) (pos y) (pos v)) ∨
    (orientZ (pos x) (pos y) (pos u) < 0 ∧ orientZ (pos x) (pos y) (pos v) < 0) := by
  decide +kernel

theorem planar : IsPlanar G :=
  ⟨_, isPlaneDrawing_of_cert G pos pos_inj pos_gen pos_sep⟩

/-! ### Every acyclic set has weight at most 1 -/

/-- 4-cycles of `G`; every vertex set of weight more than 23 contains one of them. -/
def cycles : List (List (Fin 12)) :=
  [[4, 6, 5, 7], [0, 2, 1, 4], [6, 8, 7, 9], [0, 3, 1, 5], [6, 9, 11, 10], [6, 8, 7, 10],
   [0, 4, 7, 5], [0, 4, 6, 5], [1, 4, 7, 5], [6, 9, 7, 10], [0, 2, 1, 5], [0, 3, 1, 4],
   [1, 4, 6, 5], [7, 9, 11, 10], [0, 2, 1, 3], [4, 6, 8, 7], [4, 6, 9, 7], [4, 6, 10, 7],
   [5, 6, 8, 7], [5, 6, 9, 7], [5, 6, 10, 7]]

theorem cycles_ok : ∀ c ∈ cycles, c4ok G c = true := by decide +kernel

/-- The enumeration order (heaviest vertices first, for pruning). -/
def order : List (Fin 12) := [6, 7, 0, 1, 4, 5, 2, 3, 8, 9, 10, 11]

theorem order_ok : order.Nodup ∧ ∀ v, v ∈ order := by decide +kernel

theorem subsets_ok : subsetCheck 23 cycles (order.map fun v => (v, w v)) [] 0 = true := by
  decide +kernel

theorem acyclic_weight_le (F : Finset (Fin 12)) (hF : IsAcyclicSet G F) : ∑ v ∈ F, w v ≤ 23 :=
  weight_le_of_check G w 23 cycles order order_ok cycles_ok subsets_ok F hF

theorem acyclic_y_le (F : Finset (Fin 12)) (hF : IsAcyclicSet G F) : ∑ v ∈ F, y v ≤ 1 := by
  have h := acyclic_weight_le F hF
  have : ∑ v ∈ F, y v = ((∑ v ∈ F, w v : ℕ) : ℝ) / 23 := by
    simp [y, Finset.sum_div]
  rw [this, div_le_one (by norm_num)]
  exact_mod_cast h

theorem sum_w : ∑ v, w v = 37 := by decide +kernel

theorem sum_y : ∑ v, y v = 37 / 23 := by
  simp only [y, ← Finset.sum_div]
  rw [← Nat.cast_sum, sum_w]; norm_num

theorem y_nonneg (v : Fin 12) : 0 ≤ y v := by unfold y; positivity

/-! ### Lower bounds on `va_f` -/

/-- No fractional `k`-arborization of `G` with `k < 37/23`. -/
theorem le_of_fracArborization {k : ℝ} {x : Finset (Fin 12) → ℝ}
    (hx : IsFracArborization G k x) : 37 / 23 ≤ k := by
  have := sum_le_of_fracArborization y_nonneg zero_le_one acyclic_y_le hx
  rw [sum_y, mul_one] at this; exact this

theorem le_of_measureArborization {k : ℝ} {φ : Fin 12 → Set ℝ}
    (hφ : IsMeasureArborization G k φ) : 37 / 23 ≤ k := by
  have := sum_le_of_measureArborization y_nonneg zero_le_one acyclic_y_le
    (by rw [sum_y]; norm_num) hφ
  rw [sum_y, mul_one] at this; exact this

theorem le_fracVertexArboricity : 37 / 23 ≤ fracVertexArboricity G :=
  Bkkp.le_fracVertexArboricity fun _ _ hx => le_of_fracArborization hx

theorem le_fracVertexArboricityBKKP : 37 / 23 ≤ fracVertexArboricityBKKP G :=
  Bkkp.le_fracVertexArboricityBKKP fun _ _ hφ => le_of_measureArborization hφ

/-! ### The matching upper bound: `va_f(G) = 37/23` exactly

Not needed for the refutation; it shows the bound is sharp and that the LP definition is
attained here. The forests and weights (times 23) are the LP solution in
`cand-005-n12.cover.json`, each forest listed so that every vertex has at most one neighbour
later in its list.
-/

/-- Twelve forests with weights (times 23). -/
def cover : List (List (Fin 12) × ℕ) :=
  [([2, 3, 4, 0, 5, 8, 9, 10, 11], 6),
   ([2, 3, 4, 1, 5, 8, 9, 10, 11], 1),
   ([0, 1, 6, 5, 7, 11], 8),
   ([0, 1, 3, 6, 7, 10, 11], 1),
   ([0, 1, 2, 6, 7, 10, 11], 1),
   ([0, 1, 6, 4, 7, 11], 2),
   ([0, 1, 2, 6, 7, 9, 11], 2),
   ([0, 1, 3, 6, 7, 8, 11], 2),
   ([2, 3, 4, 5, 8, 9, 7, 10], 7),
   ([2, 3, 4, 5, 8, 9, 6, 10], 1),
   ([0, 1, 4, 8, 9, 6, 10], 1),
   ([2, 3, 1, 4, 8, 9, 6, 10], 5)]

theorem cover_forests : ∀ p ∈ cover, ForestCert G p.1 := by decide +kernel

theorem cover_total : (cover.map fun p => p.2).sum = 37 := by decide +kernel

theorem cover_covers : ∀ v, 23 ≤ (cover.map fun p => if v ∈ p.1 then p.2 else 0).sum := by
  decide +kernel

/-- An explicit fractional `37/23`-arborization. -/
theorem fracArborization_37_23 :
    IsFracArborization G (37 / 23) (listWeights (cover.map fun p => (p.1, (p.2 : ℝ) / 23))) := by
  have := isFracArborization_of_natList G cover 23 37 (by norm_num) cover_forests cover_total
    cover_covers
  norm_num at this ⊢
  exact this

/-- `va_f(G) = 37/23`. -/
theorem fracVertexArboricity_eq : fracVertexArboricity G = 37 / 23 :=
  le_antisymm
    (csInf_le ⟨37 / 23, fun _ ⟨_, hx⟩ => le_of_fracArborization hx⟩ ⟨_, fracArborization_37_23⟩)
    le_fracVertexArboricity

end Bkkp.W12
