import Bkkp.Planar
import Bkkp.Check
import Bkkp.Duality

/-!
# The witness `cand-001-n16` (16 vertices, 28 edges)

Source: `witnesses/W16.json` (search name `cand-001-n16`)
(sha256 d73823c34322a55634cd6ef53c1e4c1d09bbc266cc4e4652641d3af4c3132ed2).
The edge list and the weights (times 22) are copied verbatim from that file; the colouring,
the drawing and the cycle list are certificate data from `gen/gen_instance.py`, re-checked here
by the kernel.
-/

namespace Bkkp.W16

/-- The edges, as in the JSON file. -/
def edges : List (Fin 16 × Fin 16) :=
  [(0, 3), (0, 7), (0, 8), (0, 10), (1, 3), (1, 5), (1, 10), (2, 3), (2, 7), (2, 8), (2, 10),
   (3, 4), (3, 12), (3, 13), (3, 14), (3, 15), (4, 9), (4, 10), (4, 11), (5, 15), (6, 13),
   (6, 14), (9, 12), (10, 12), (10, 14), (10, 15), (10, 13), (11, 12)]

/-- The graph. -/
def G : SimpleGraph (Fin 16) := graphOf edges

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel (graphOf edges).Adj)

/-- The weights times 22 (the JSON weights are `1/11, 1/11, 1/11, 3/11, …`). -/
def w : Fin 16 → ℕ := ![2, 2, 2, 6, 2, 2, 2, 1, 1, 1, 6, 1, 2, 2, 2, 2]

/-- The weights. -/
noncomputable def y (v : Fin 16) : ℝ := (w v : ℝ) / 22

theorem card_edges : G.edgeFinset.card = 28 := by decide +kernel

/-! ### Triangle-free (bipartite) -/

def colour : Fin 16 → Bool :=
  ![false, false, false, true, false, true, true, true, true, true, true, true, false, false,
    false, false]

theorem colour_ok : ∀ u v, G.Adj u v → colour u ≠ colour v := by decide +kernel

theorem cliqueFree : G.CliqueFree 3 := cliqueFree_of_colouring G colour colour_ok

/-! ### Planar -/

/-- Integer coordinates of a straight-line plane drawing. -/
def pos : Fin 16 → ℤ × ℤ :=
  ![(-1, 2), (68, 10), (148, 131), (281, 1), (161, 109), (88, 21), (158, 61), (81, 52),
    (138, 141), (170, 89), (92, 38), (150, 88), (158, 78), (162, 48), (161, 69), (91, 28)]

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

/-- 4-cycles of `G`; every vertex set of weight more than 22 contains one of them. -/
def cycles : List (List (Fin 16)) :=
  [[0, 3, 1, 10], [2, 3, 4, 10], [3, 12, 10, 13], [3, 14, 10, 15], [1, 3, 15, 5],
   [6, 13, 10, 14], [0, 7, 2, 8], [4, 9, 12, 11], [1, 5, 15, 10], [3, 13, 6, 14],
   [0, 3, 15, 10], [3, 12, 10, 14], [1, 3, 2, 10], [3, 4, 10, 13], [0, 3, 2, 7], [0, 3, 2, 8],
   [4, 9, 12, 10], [4, 10, 12, 11], [2, 3, 15, 10], [3, 4, 10, 14], [0, 7, 2, 10],
   [0, 8, 2, 10], [3, 4, 9, 12], [3, 4, 11, 12], [1, 3, 15, 10], [3, 13, 10, 14],
   [0, 3, 12, 10], [0, 3, 13, 10], [0, 3, 14, 10], [1, 3, 4, 10], [3, 4, 10, 15],
   [0, 3, 4, 10], [1, 3, 12, 10], [1, 3, 13, 10], [1, 3, 14, 10], [2, 3, 12, 10],
   [2, 3, 13, 10], [2, 3, 14, 10], [3, 12, 10, 15], [3, 13, 10, 15]]

theorem cycles_ok : ∀ c ∈ cycles, c4ok G c = true := by decide +kernel

/-- The enumeration order (heaviest vertices first, for pruning). -/
def order : List (Fin 16) := [3, 10, 0, 1, 2, 4, 5, 6, 12, 13, 14, 15, 7, 8, 9, 11]

theorem order_ok : order.Nodup ∧ ∀ v, v ∈ order := by decide +kernel

theorem subsets_ok : subsetCheck 22 cycles (order.map fun v => (v, w v)) [] 0 = true := by
  decide +kernel

theorem acyclic_weight_le (F : Finset (Fin 16)) (hF : IsAcyclicSet G F) : ∑ v ∈ F, w v ≤ 22 :=
  weight_le_of_check G w 22 cycles order order_ok cycles_ok subsets_ok F hF

theorem acyclic_y_le (F : Finset (Fin 16)) (hF : IsAcyclicSet G F) : ∑ v ∈ F, y v ≤ 1 := by
  have h := acyclic_weight_le F hF
  have : ∑ v ∈ F, y v = ((∑ v ∈ F, w v : ℕ) : ℝ) / 22 := by
    simp [y, Finset.sum_div]
  rw [this, div_le_one (by norm_num)]
  exact_mod_cast h

theorem sum_w : ∑ v, w v = 36 := by decide +kernel

theorem sum_y : ∑ v, y v = 18 / 11 := by
  simp only [y, ← Finset.sum_div]
  rw [← Nat.cast_sum, sum_w]; norm_num

theorem y_nonneg (v : Fin 16) : 0 ≤ y v := by unfold y; positivity

/-! ### Lower bounds on `va_f` -/

/-- No fractional `k`-arborization of `G` with `k < 18/11`. -/
theorem le_of_fracArborization {k : ℝ} {x : Finset (Fin 16) → ℝ}
    (hx : IsFracArborization G k x) : 18 / 11 ≤ k := by
  have := sum_le_of_fracArborization y_nonneg zero_le_one acyclic_y_le hx
  rw [sum_y, mul_one] at this; exact this

theorem le_of_measureArborization {k : ℝ} {φ : Fin 16 → Set ℝ}
    (hφ : IsMeasureArborization G k φ) : 18 / 11 ≤ k := by
  have := sum_le_of_measureArborization y_nonneg zero_le_one acyclic_y_le
    (by rw [sum_y]; norm_num) hφ
  rw [sum_y, mul_one] at this; exact this

theorem le_fracVertexArboricity : 18 / 11 ≤ fracVertexArboricity G :=
  Bkkp.le_fracVertexArboricity fun _ _ hx => le_of_fracArborization hx

theorem le_fracVertexArboricityBKKP : 18 / 11 ≤ fracVertexArboricityBKKP G :=
  Bkkp.le_fracVertexArboricityBKKP fun _ _ hφ => le_of_measureArborization hφ

end Bkkp.W16
