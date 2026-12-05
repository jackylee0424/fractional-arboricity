import SupBkkp.Family

/-!
# `G(D,k)` is planar, for all `D` and `k ≥ 1`: an explicit recursive straight-line drawing

**The drawing** (`posT k j : TV k j → ℝ × ℝ`), in the standard frame of a gadget of height `j`:

* the terminals are at `P0 = (-1, 0)` and `Q0 = (1, 0)` (`term false`, `term true`);
* block `i` (`0 ≤ i < k`) lives in the image of the closed diamond
  `Ucl = {|x| + |y| ≤ 1}` under the affine map
  `Φ k i (u, v) = (v / (8k), (cen i + u) / (4k))`, `cen i = 4i + 2 - 2k`:
  a thin diamond around the vertical segment from `(0, (cen i - 1)/(4k))` to
  `(0, (cen i + 1)/(4k))`. These `k` diamonds are disjoint and lie inside the open diamond `U`;
* `T_0`: single `i` is at `Φ k i (0,0) = (0, cen i / (4k))`;
* `T_{j+1}`: block `i` is the drawing of `TV k j` (the block's pair and its inner gadget)
  mapped by `Φ k i`. So the pair of block `i` is at `(0, (cen i ∓ 1)/(4k))`, and the inner
  gadget is a scaled, rotated copy drawn inside the block's diamond.

All top vertices lie on the `y`-axis; the edges from the terminals form two fans.

**The proof** (`good`): by induction on `j`, the drawing is a plane drawing (`IsPlaneDrawing`,
the definition from `Statement.lean`) and every gadget vertex lies in the open diamond `U`.
In the step, the edges of `T_{j+1}` are of two kinds: *fan edges* `terminal — top vertex`, and
*block edges*, the `Φ k i`-images of edges of `TV k j`. Then:

* fan edge vs fan edge: two segments from `(±1, 0)` to points of the `y`-axis (`E1E1`);
* block edge vs block edge: in different blocks they lie in disjoint diamonds (`Φ_block_eq`);
  in the same block, pull back along the injective affine map `Φ k i` (`Φ_seg_preimage`) and
  use the induction hypothesis;
* fan edge vs block edge: a fan segment meets the closed diamond of a block only at a corner,
  i.e. at the image of a terminal of `TV k j` (`E1_diamond`), which is a top vertex; by the
  induction hypothesis it is an endpoint of the block edge.

Only elementary real arithmetic is used (segments are parametrised and everything reduces to
linear inequalities).
-/

namespace Bkkp.Sup

open Set

/-! ### Basic geometry -/

/-- `±1`. -/
noncomputable def sgn (s : Bool) : ℝ := if s then 1 else -1

/-- The terminal positions: `term false = (-1, 0)`, `term true = (1, 0)`. -/
noncomputable def term (s : Bool) : ℝ × ℝ := (sgn s, 0)

/-- The open diamond `|x| + |y| < 1`. -/
def U : Set (ℝ × ℝ) := {z | z.1 + z.2 < 1 ∧ z.1 - z.2 < 1 ∧ -z.1 + z.2 < 1 ∧ -z.1 - z.2 < 1}

/-- The closed diamond `|x| + |y| ≤ 1`. -/
def Ucl : Set (ℝ × ℝ) := {z | z.1 + z.2 ≤ 1 ∧ z.1 - z.2 ≤ 1 ∧ -z.1 + z.2 ≤ 1 ∧ -z.1 - z.2 ≤ 1}

lemma U_subset_Ucl : U ⊆ Ucl := fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩

lemma sgn_cases (s : Bool) : sgn s = 1 ∨ sgn s = -1 := by cases s <;> simp [sgn]

lemma term_not_mem_U (s : Bool) : term s ∉ U := by
  cases s <;> simp [term, sgn, U]

lemma term_mem_Ucl (s : Bool) : term s ∈ Ucl := by
  cases s <;> simp [term, sgn, Ucl]

lemma term_injective : Function.Injective term := by
  intro a b h
  have := congrArg Prod.fst h
  cases a <;> cases b <;> simp [term, sgn] at this <;> norm_num at this <;> rfl

lemma seg_param {a b z : ℝ × ℝ} (h : z ∈ segment ℝ a b) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ z.1 = τ * a.1 + (1 - τ) * b.1 ∧ z.2 = τ * a.2 + (1 - τ) * b.2 := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := h
  obtain rfl : β = 1 - α := by linarith
  exact ⟨α, hα, by linarith, by simp, by simp⟩

/-- The closed diamond is convex. -/
lemma seg_subset_Ucl {a b z : ℝ × ℝ} (ha : a ∈ Ucl) (hb : b ∈ Ucl) (hz : z ∈ segment ℝ a b) :
    z ∈ Ucl := by
  obtain ⟨τ, h0, h1, e1, e2⟩ := seg_param hz
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have h1' : 0 ≤ 1 - τ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e1, e2] <;>
    nlinarith [mul_le_mul_of_nonneg_left a1 h0, mul_le_mul_of_nonneg_left a2 h0,
      mul_le_mul_of_nonneg_left a3 h0, mul_le_mul_of_nonneg_left a4 h0,
      mul_le_mul_of_nonneg_left b1 h1', mul_le_mul_of_nonneg_left b2 h1',
      mul_le_mul_of_nonneg_left b3 h1', mul_le_mul_of_nonneg_left b4 h1']

/-! ### Fan edges: segments from a terminal to a point `(0, y)` of the `y`-axis -/

lemma E1_param {s : Bool} {y : ℝ} {z : ℝ × ℝ} (hz : z ∈ segment ℝ (term s) (0, y)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ z = (τ * sgn s, (1 - τ) * y) := by
  obtain ⟨τ, h0, h1, e1, e2⟩ := seg_param hz
  exact ⟨τ, h0, h1, Prod.ext (by rw [e1]; simp [term]) (by rw [e2]; simp [term])⟩

/-- A fan edge lies in `U` except for its terminal endpoint. -/
lemma E1_U {s : Bool} {y : ℝ} {z : ℝ × ℝ} (hy1 : -1 < y) (hy2 : y < 1)
    (hz : z ∈ segment ℝ (term s) (0, y)) : z ∈ U ∨ z = term s := by
  obtain ⟨τ, h0, h1, rfl⟩ := E1_param hz
  rcases eq_or_lt_of_le h1 with hτ | hτ
  · right; simp [hτ, term]
  · left
    have hp : 0 < 1 - τ := by linarith
    have q1 := mul_lt_mul_of_pos_left hy2 hp
    have q2 := mul_lt_mul_of_pos_left (show -y < 1 by linarith) hp
    rcases sgn_cases s with h | h <;> simp only [U, h, mem_setOf_eq] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- A point of the `y`-axis on a fan edge is its top endpoint. -/
lemma E1_x0 {s : Bool} {y y' : ℝ} (hz : ((0 : ℝ), y') ∈ segment ℝ (term s) (0, y)) : y' = y := by
  obtain ⟨τ, -, -, e⟩ := E1_param hz
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only at e1 e2
  have : τ = 0 := by rcases sgn_cases s with h | h <;> rw [h] at e1 <;> linarith
  rw [e2, this]; ring

/-- The other terminal is not on a fan edge. -/
lemma E1_term {s s' : Bool} {y : ℝ} (hz : term s' ∈ segment ℝ (term s) (0, y)) : s' = s := by
  obtain ⟨τ, h0, -, e⟩ := E1_param hz
  have e1 := congrArg Prod.fst e
  simp only [term] at e1
  cases s <;> cases s' <;> simp [sgn] at e1 <;> first | rfl | linarith

/-- Two distinct fan edges meet only in a common endpoint. -/
lemma E1E1 {s s' : Bool} {y y' : ℝ} {z : ℝ × ℝ} (hne : s = s' → y ≠ y')
    (hz : z ∈ segment ℝ (term s) (0, y)) (hz' : z ∈ segment ℝ (term s') (0, y')) :
    (z = term s ∧ z = term s') ∨ (z = (0, y) ∧ z = (0, y')) := by
  obtain ⟨τ, h0, h1, rfl⟩ := E1_param hz
  obtain ⟨τ', h0', h1', e⟩ := E1_param hz'
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only at e1 e2
  by_cases hs : s = s'
  · subst hs
    have hττ : τ = τ' := by rcases sgn_cases s with h | h <;> rw [h] at e1 <;> linarith
    subst hττ
    have hyy := hne rfl
    have : τ = 1 := by
      by_contra hτ
      have : (1 - τ) * (y - y') = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hτ (by linarith)
      · exact hyy (by linarith)
    left; subst this; simp [term]
  · have hs' : sgn s' = - sgn s := by
      cases s <;> cases s' <;> simp_all [sgn]
    rw [hs'] at e1
    have : τ = 0 := by rcases sgn_cases s with h | h <;> rw [h] at e1 <;> linarith
    have : τ' = 0 := by rcases sgn_cases s with h | h <;> rw [h] at e1 <;> linarith
    subst τ τ'
    right
    simp only [sub_zero, one_mul] at e2
    exact ⟨by simp, by simp [e2]⟩

/-! ### The block maps -/

/-- `4i + 2 - 2k`: block `i` occupies heights `(cen i ± 1)/(4k)`. -/
noncomputable def cen (k : ℕ) (i : Fin k) : ℝ := 4 * ((i : ℕ) : ℝ) + 2 - 2 * (k : ℝ)

/-- The affine map placing a copy of the standard frame into block `i`. -/
noncomputable def Φ (k : ℕ) (i : Fin k) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((4 * (k : ℝ))⁻¹ / 2 * z.2, (4 * (k : ℝ))⁻¹ * (cen k i + z.1))

/-- Height of the top vertex `term t` of block `i`: `(cen i ± 1)/(4k)`. -/
noncomputable def yT (k : ℕ) (i : Fin k) (t : Bool) : ℝ := (4 * (k : ℝ))⁻¹ * (cen k i + sgn t)

/-- Height of the single of block `i` in `T_0`: `cen i/(4k)`. -/
noncomputable def yS (k : ℕ) (i : Fin k) : ℝ := (4 * (k : ℝ))⁻¹ * cen k i

section blocks

variable {k : ℕ} (hk : 0 < k)
include hk

lemma kpos : (0 : ℝ) < k := by exact_mod_cast hk

omit hk in
lemma cen_bounds (i : Fin k) : 2 - 2 * (k : ℝ) ≤ cen k i ∧ cen k i ≤ 2 * (k : ℝ) - 2 := by
  have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
  constructor <;> simp only [cen] <;> linarith

lemma Φ_eq {i : Fin k} {w z : ℝ × ℝ} (h : Φ k i w = z) :
    w.2 = 8 * k * z.1 ∧ w.1 = 4 * k * z.2 - cen k i := by
  have hk0 : (4 * (k : ℝ)) ≠ 0 := by have := kpos hk; positivity
  subst h
  simp only [Φ]
  constructor
  · rw [show 8 * (k : ℝ) * ((4 * (k : ℝ))⁻¹ / 2 * w.2) = (4 * (k : ℝ)) * (4 * (k : ℝ))⁻¹ * w.2
      by ring, mul_inv_cancel₀ hk0, one_mul]
  · rw [show 4 * (k : ℝ) * ((4 * (k : ℝ))⁻¹ * (cen k i + w.1)) - cen k i =
      (4 * (k : ℝ)) * (4 * (k : ℝ))⁻¹ * (cen k i + w.1) - cen k i by ring,
      mul_inv_cancel₀ hk0, one_mul]
    ring

lemma Φ_injective (i : Fin k) : Function.Injective (Φ k i) := by
  intro w w' h
  obtain ⟨a1, a2⟩ := Φ_eq hk h
  obtain ⟨b1, b2⟩ := Φ_eq hk (rfl : Φ k i w' = Φ k i w')
  exact Prod.ext (by linarith) (by linarith)

omit hk in
lemma fin_eq_of_close {i i' : Fin k} (h1 : ((i : ℕ) : ℝ) - (i' : ℕ) < 1)
    (h2 : ((i' : ℕ) : ℝ) - (i : ℕ) < 1) : i = i' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast h
    linarith
  · have : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    linarith

/-- The closed diamonds of different blocks are disjoint. -/
lemma Φ_block_eq {i i' : Fin k} {w w' : ℝ × ℝ} (hw : w ∈ Ucl) (hw' : w' ∈ Ucl)
    (h : Φ k i w = Φ k i' w') : i = i' := by
  obtain ⟨-, a2⟩ := Φ_eq hk h
  obtain ⟨-, b2⟩ := Φ_eq hk (rfl : Φ k i' w' = Φ k i' w')
  obtain ⟨c1, c2, c3, c4⟩ := hw
  obtain ⟨d1, d2, d3, d4⟩ := hw'
  have e : 4 * (((i : ℕ) : ℝ) - (i' : ℕ)) = w'.1 - w.1 := by
    simp only [cen] at a2 b2; linarith
  exact fin_eq_of_close (by linarith) (by linarith)

/-- The closed diamond of a block lies in the open diamond `U`. -/
lemma Φ_mem_U (i : Fin k) {w : ℝ × ℝ} (hw : w ∈ Ucl) : Φ k i w ∈ U := by
  obtain ⟨a1, a2⟩ := Φ_eq hk (rfl : Φ k i w = Φ k i w)
  obtain ⟨c1, c2, c3, c4⟩ := hw
  obtain ⟨l, u⟩ := cen_bounds i
  have hk' := kpos hk
  set z := Φ k i w
  simp only [U, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc <;>
    nlinarith [mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 8 * k by positivity)]

omit hk in
/-- A point on the image of a segment comes from a point of the segment. -/
lemma Φ_seg_preimage (i : Fin k) {a b z' : ℝ × ℝ} (h : z' ∈ segment ℝ (Φ k i a) (Φ k i b)) :
    ∃ z ∈ segment ℝ a b, Φ k i z = z' := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := h
  refine ⟨α • a + β • b, ⟨α, β, hα, hβ, hαβ, rfl⟩, Prod.ext ?_ ?_⟩
  · simp only [Φ, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    ring
  · simp only [Φ, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    linear_combination (-((4 * (k : ℝ))⁻¹ * cen k i)) * hαβ

omit hk in
lemma Φ_term (i : Fin k) (t : Bool) : Φ k i (term t) = (0, yT k i t) := by
  simp [Φ, term, yT]

omit hk in
lemma Φ_zero (i : Fin k) : Φ k i (0, 0) = (0, yS k i) := by
  simp [Φ, yS]

lemma yT_mul (i : Fin k) (t : Bool) : 4 * (k : ℝ) * yT k i t = cen k i + sgn t := by
  have := kpos hk
  simp only [yT]; field_simp

lemma yT_bounds (i : Fin k) (t : Bool) : -1 < yT k i t ∧ yT k i t < 1 := by
  have h := yT_mul hk i t
  obtain ⟨l, u⟩ := cen_bounds i
  have hk' := kpos hk
  constructor <;> by_contra hc <;> push Not at hc <;> rcases sgn_cases t with e | e <;>
    rw [e] at h <;>
    nlinarith [mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 4 * k by positivity)]

lemma yT_injective {i i' : Fin k} {t t' : Bool} (h : yT k i t = yT k i' t') : i = i' ∧ t = t' := by
  have h' : Φ k i (term t) = Φ k i' (term t') := by rw [Φ_term, Φ_term, h]
  obtain rfl := Φ_block_eq hk (term_mem_Ucl t) (term_mem_Ucl t') h'
  exact ⟨rfl, term_injective (Φ_injective hk i h')⟩

/-- The top vertices of every block are outside the open strip of block `i`'s diamond. -/
lemma yT_far (i i' : Fin k) (t : Bool) :
    cen k i + 1 ≤ 4 * k * yT k i' t ∨ 4 * k * yT k i' t ≤ cen k i - 1 := by
  rw [yT_mul hk]
  simp only [cen]
  rcases lt_trichotomy (i : ℕ) (i' : ℕ) with h | h | h
  · left
    have : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast h
    rcases sgn_cases t with e | e <;> rw [e] <;> linarith
  · have : ((i : ℕ) : ℝ) = (i' : ℕ) := by exact_mod_cast h
    rcases sgn_cases t with e | e <;> rw [e]
    · left; linarith
    · right; linarith
  · right
    have : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    rcases sgn_cases t with e | e <;> rw [e] <;> linarith

lemma yT_le (i : Fin k) (t : Bool) : -1 ≤ yT k i t ∧ yT k i t ≤ 1 :=
  ⟨(yT_bounds hk i t).1.le, (yT_bounds hk i t).2.le⟩

/-- **A fan edge meets the closed diamond of a block only at a corner**, i.e. at the image of
a terminal. (The fan edge ends at a point `(0, y)` whose height is outside the open strip of the
block.) -/
lemma E1_diamond {s : Bool} {y : ℝ} {z w : ℝ × ℝ} {i : Fin k}
    (hz : z ∈ segment ℝ (term s) (0, y)) (hw : Φ k i w = z) (hwU : w ∈ Ucl)
    (hy1 : -1 ≤ y) (hy2 : y ≤ 1)
    (hfar : cen k i + 1 ≤ 4 * k * y ∨ 4 * k * y ≤ cen k i - 1) : ∃ b, w = term b := by
  obtain ⟨τ, h0, h1, rfl⟩ := E1_param hz
  obtain ⟨a1, a2⟩ := Φ_eq hk hw
  simp only at a1 a2
  obtain ⟨c1, c2, c3, c4⟩ := hwU
  have hK := kpos hk
  have hτy1 : τ * y ≤ τ := by nlinarith
  have hτy2 : -τ ≤ τ * y := by nlinarith
  have hKτ : 0 ≤ (k : ℝ) * τ := by positivity
  -- in both cases the fan edge can only touch the diamond at `τ = 0`
  have hτ : τ = 0 := by
    by_contra hτ
    have hpos : 0 < (k : ℝ) * τ := mul_pos hK (lt_of_le_of_ne h0 (Ne.symm hτ))
    have q1 := mul_le_mul_of_nonneg_left hτy1 hK.le
    have q2 := mul_le_mul_of_nonneg_left hτy2 hK.le
    rcases hfar with hf | hf <;> rcases sgn_cases s with e | e <;> rw [e] at a1 <;> nlinarith
  subst hτ
  simp only [zero_mul, sub_zero, one_mul, mul_zero] at a1 a2
  rcases hfar with hf | hf
  · refine ⟨true, Prod.ext ?_ ?_⟩ <;> simp [term, sgn] <;> linarith
  · refine ⟨false, Prod.ext ?_ ?_⟩ <;> simp [term, sgn] <;> linarith

end blocks

/-! ### The drawing -/

/-- Positions of the vertices of `TV k j` in the standard frame. -/
noncomputable def posT (k : ℕ) : ∀ j, TV k j → ℝ × ℝ
  | _, .inl s => term s
  | 0, .inr i => Φ k i (0, 0)
  | j + 1, .inr g => Φ k (g : Fin k × TV k j).1 (posT k j (g : Fin k × TV k j).2)

@[simp] lemma posT_inl (k j : ℕ) (s : Bool) : posT k j (.inl s) = term s := by
  cases j <;> rfl

@[simp] lemma posT_zero_inr (k : ℕ) (i : Gd k 0) : posT k 0 (.inr i) = Φ k i (0, 0) := rfl

@[simp] lemma posT_bv (k j : ℕ) (i : Fin k) (t : TV k j) :
    posT k (j + 1) (bv i t) = Φ k i (posT k j t) := rfl

/-! ### Reduction of `IsPlaneDrawing` to oriented edges -/

lemma isPlaneDrawing_of_oriented {V : Type*} (G : SimpleGraph V) (p : V → ℝ × ℝ)
    (R : V → V → Prop) (hR : ∀ u v, G.Adj u v → R u v ∨ R v u)
    (hinj : Function.Injective p)
    (hvert : ∀ u v w, G.Adj u v → R u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v))
    (hint : ∀ u v x y, G.Adj u v → G.Adj x y → R u v → R x y → s(u, v) ≠ s(x, y) →
      ∀ z ∈ segment ℝ (p u) (p v), z ∈ segment ℝ (p x) (p y) →
        (z = p u ∨ z = p v) ∧ (z = p x ∨ z = p y)) :
    IsPlaneDrawing G p := by
  refine ⟨hinj, fun u v w huv hwu hwv => ?_, fun u v x y huv hxy hne z hz => ?_⟩
  · rcases hR u v huv with r | r
    · exact hvert u v w huv r hwu hwv
    · rw [segment_symm]; exact hvert v u w huv.symm r hwv hwu
  · obtain ⟨h1, h2⟩ := hz
    have key : ∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) → R u v →
        z ∈ segment ℝ (p u) (p v) → z ∈ segment ℝ (p x) (p y) →
        (z = p u ∨ z = p v) ∧ (z = p x ∨ z = p y) := by
      intro u v x y huv hxy hne ru h1 h2
      rcases hR x y hxy with r | r
      · exact hint u v x y huv hxy ru r hne z h1 h2
      · have := hint u v y x huv hxy.symm ru r (by rwa [Sym2.eq_swap (a := y)]) z h1
          (by rwa [segment_symm])
        exact ⟨this.1, this.2.symm⟩
    have res : (z = p u ∨ z = p v) ∧ (z = p x ∨ z = p y) := by
      rcases hR u v huv with r | r
      · exact key u v x y huv hxy hne r h1 h2
      · have := key v u x y huv.symm hxy (by rwa [Sym2.eq_swap]) r (by rwa [segment_symm]) h2
        exact ⟨this.1.symm, this.2⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact res

/-! ### The induction -/

/-- The invariant: a plane drawing with every gadget vertex in the open diamond `U`. -/
structure Good (k j : ℕ) : Prop where
  plane : IsPlaneDrawing (tgraph k j) (posT k j)
  inner : ∀ g : Gd k j, posT k j (.inr g) ∈ U

lemma Good.mem_Ucl {k j : ℕ} (G : Good k j) (v : TV k j) : posT k j v ∈ Ucl := by
  rcases v with s | g
  · rw [posT_inl]; exact term_mem_Ucl s
  · exact U_subset_Ucl (G.inner g)

lemma Good.seg_mem_Ucl {k j : ℕ} (G : Good k j) {a b : TV k j} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (posT k j a) (posT k j b)) : z ∈ Ucl :=
  seg_subset_Ucl (G.mem_Ucl a) (G.mem_Ucl b) hz

/-- `posT` of a terminal-position point identifies the terminal. -/
lemma Good.eq_inl {k j : ℕ} (G : Good k j) {a : TV k j} {b : Bool} (h : posT k j a = term b) :
    a = .inl b := G.plane.1 (by rw [h, posT_inl])

theorem good_zero {k : ℕ} (hk : 0 < k) : Good k 0 := by
  -- positions: terminals `term s`, singles `(0, yS k i)`
  have hpos : ∀ i : Gd k 0, posT k 0 (.inr i) = (0, yS k i) := fun i => by
    rw [posT_zero_inr, Φ_zero]
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Ucl := by simp [Ucl]
  have ys_inj : ∀ i i' : Fin k, yS k i = yS k i' → i = i' := by
    intro i i' h
    have h' : Φ k i (0, 0) = Φ k i' (0, 0) := by rw [Φ_zero, Φ_zero, h]
    exact Φ_block_eq hk h00 h00 h'
  have ys_bd : ∀ i, -1 < yS k i ∧ yS k i < 1 := by
    intro i
    have h1 : Φ k i (0, 0) ∈ U := Φ_mem_U hk i h00
    rw [Φ_zero] at h1
    obtain ⟨u1, u2, -, -⟩ := h1
    simp only at u1 u2
    exact ⟨by linarith, by linarith⟩
  -- every edge is `terminal — single`
  have hadj : ∀ u v : TV k 0, (tgraph k 0).Adj u v →
      (∃ s i, u = .inl s ∧ v = .inr i) ∨ (∃ s i, v = .inl s ∧ u = .inr i) := by
    intro u v h
    rcases u with s | i <;> rcases v with s' | i'
    · exact absurd h (by change ¬ tadj k 0 _ _; simp)
    · exact Or.inl ⟨s, i', rfl, rfl⟩
    · exact Or.inr ⟨s', i, rfl, rfl⟩
    · exact absurd h (by change ¬ tadj k 0 _ _; simp)
  refine ⟨isPlaneDrawing_of_oriented _ _ (fun u v => ∃ s i, u = .inl s ∧ v = .inr i) hadj
    ?_ ?_ ?_, fun i => ?_⟩
  · -- injective
    intro u v h
    rcases u with s | i <;> rcases v with s' | i'
    · rw [posT_inl, posT_inl] at h; rw [term_injective h]
    · rw [posT_inl, hpos] at h
      have := congrArg Prod.fst h
      simp only [term] at this
      rcases sgn_cases s with e | e <;> rw [e] at this <;> norm_num at this
    · rw [posT_inl, hpos] at h
      have := congrArg Prod.fst h
      simp only [term] at this
      rcases sgn_cases s' with e | e <;> rw [e] at this <;> norm_num at this
    · rw [hpos, hpos] at h
      rw [ys_inj i i' (congrArg Prod.snd h)]
  · -- no vertex on a non-incident edge
    rintro u v w - ⟨s, i, rfl, rfl⟩ hwu hwv hw
    rw [posT_inl, hpos] at hw
    rcases w with s' | i'
    · rw [posT_inl] at hw
      exact hwu (by rw [E1_term hw])
    · rw [hpos] at hw
      exact hwv (by rw [ys_inj i' i (E1_x0 hw)])
  · -- two edges meet only in common endpoints
    rintro u v x y - - ⟨s, i, rfl, rfl⟩ ⟨s', i', rfl, rfl⟩ hne z hz hz'
    simp only [posT_inl, hpos] at hz hz' ⊢
    have hne' : s = s' → yS k i ≠ yS k i' := by
      rintro rfl h
      exact hne (by rw [ys_inj i i' h])
    rcases E1E1 hne' hz hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩
  · rw [hpos]
    obtain ⟨h1, h2⟩ := ys_bd i
    simp only [U, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The oriented edges of `TV k (j+1)`: fan edges `terminal — top vertex`, and block edges. -/
def Rsucc (k j : ℕ) (u v : TV k (j + 1)) : Prop :=
  (∃ s i t, u = .inl s ∧ v = bv i (.inl t)) ∨
  (∃ i a b, u = bv i a ∧ v = bv i b ∧ (tgraph k j).Adj a b)

lemma adj_succ (k j : ℕ) (u v : TV k (j + 1)) (h : (tgraph k (j + 1)).Adj u v) :
    Rsucc k j u v ∨ Rsucc k j v u := by
  rcases u with s | ⟨i, a⟩ <;> rcases v with s' | ⟨i', b⟩
  · exact absurd h (by change ¬ tadj k (j + 1) _ _; simp)
  · change tadj k (j + 1) (.inl s) (.inr ((i', b) : Fin k × TV k j)) at h
    rw [tadj_inl_inr] at h
    rcases b with t | g
    · exact Or.inl (Or.inl ⟨s, i', t, rfl, rfl⟩)
    · simp at h
  · change tadj k (j + 1) (.inr ((i, a) : Fin k × TV k j)) (.inl s') at h
    rw [tadj_inr_inl] at h
    rcases a with t | g
    · exact Or.inr (Or.inl ⟨s', i, t, rfl, rfl⟩)
    · simp at h
  · obtain ⟨rfl, hab⟩ := (tadj_succ_inr_inr k j i i' a b).1 h
    exact Or.inl (Or.inr ⟨i, a, b, rfl, rfl, hab⟩)

/-- Fan edge vs block edge. -/
lemma fan_block {k j : ℕ} (hk : 0 < k) (G : Good k j) {s : Bool} {i' : Fin k} {t : Bool}
    {i : Fin k} {a b : TV k j} (hab : (tgraph k j).Adj a b) {z : ℝ × ℝ}
    (hz1 : z ∈ segment ℝ (term s) (Φ k i' (term t)))
    (hz2 : z ∈ segment ℝ (Φ k i (posT k j a)) (Φ k i (posT k j b))) :
    (z = term s ∨ z = Φ k i' (term t)) ∧
      (z = Φ k i (posT k j a) ∨ z = Φ k i (posT k j b)) := by
  rw [Φ_term] at hz1 ⊢
  obtain ⟨z0, hz0, rfl⟩ := Φ_seg_preimage i hz2
  obtain ⟨b0, hb0⟩ := E1_diamond hk hz1 rfl (G.seg_mem_Ucl hz0) (yT_le hk i' t).1
    (yT_le hk i' t).2 (yT_far hk i i' t)
  subst hb0
  -- the corner `term b0 = posT (inl b0)` is on the edge `a b`, so it is an endpoint
  have hend : Sum.inl b0 = a ∨ Sum.inl b0 = b := by
    by_contra hc
    push Not at hc
    exact G.plane.2.1 a b (.inl b0) hab hc.1 hc.2 (by rw [posT_inl]; exact hz0)
  refine ⟨Or.inr ?_, ?_⟩
  · rw [Φ_term] at hz1 ⊢
    rw [E1_x0 hz1]
  · rcases hend with rfl | rfl
    · left; rw [posT_inl]
    · right; rw [posT_inl]

theorem good_succ {k j : ℕ} (hk : 0 < k) (G : Good k j) : Good k (j + 1) := by
  refine ⟨isPlaneDrawing_of_oriented _ _ (Rsucc k j) (adj_succ k j) ?_ ?_ ?_, ?_⟩
  · -- injective
    intro u v h
    rcases u with s | ⟨i, a⟩ <;> rcases v with s' | ⟨i', b⟩
    · rw [posT_inl, posT_inl] at h; rw [term_injective h]
    · rw [posT_inl] at h
      have hU : posT k (j + 1) (bv i' b) ∈ U :=
        Φ_mem_U hk i' (G.mem_Ucl b)
      rw [← h] at hU
      exact absurd hU (term_not_mem_U s)
    · rw [posT_inl] at h
      have hU : posT k (j + 1) (bv i a) ∈ U :=
        Φ_mem_U hk i (G.mem_Ucl a)
      rw [h] at hU
      exact absurd hU (term_not_mem_U s')
    · change Φ k i (posT k j a) = Φ k i' (posT k j b) at h
      obtain rfl := Φ_block_eq hk (G.mem_Ucl a) (G.mem_Ucl b) h
      rw [G.plane.1 (Φ_injective hk _ h)]
  · -- no vertex on a non-incident edge
    rintro u v w - r hwu hwv hw
    rcases r with ⟨s, i, t, rfl, rfl⟩ | ⟨i, a, b, rfl, rfl, hab⟩
    · -- fan edge
      simp only [posT_inl, posT_bv, Φ_term] at hw
      rcases w with s' | ⟨i', c⟩
      · rw [posT_inl] at hw; exact hwu (by rw [E1_term hw])
      · change Φ k i' (posT k j c) ∈ _ at hw
        obtain ⟨b0, hb0⟩ := E1_diamond hk hw rfl (G.mem_Ucl c) (yT_le hk i t).1
          (yT_le hk i t).2 (yT_far hk i' i t)
        obtain rfl := G.eq_inl hb0
        rw [posT_inl, Φ_term] at hw
        obtain ⟨rfl, rfl⟩ := yT_injective hk (E1_x0 hw)
        exact hwv rfl
    · -- block edge
      change _ ∈ segment ℝ (Φ k i (posT k j a)) (Φ k i (posT k j b)) at hw
      obtain ⟨z0, hz0, he⟩ := Φ_seg_preimage i hw
      have hz0U := G.seg_mem_Ucl hz0
      rcases w with s' | ⟨i', c⟩
      · rw [posT_inl] at he
        have hU := Φ_mem_U hk i hz0U
        rw [he] at hU
        exact term_not_mem_U s' hU
      · change Φ k i z0 = Φ k i' (posT k j c) at he
        obtain rfl := Φ_block_eq hk hz0U (G.mem_Ucl c) he
        have := Φ_injective hk _ he
        subst this
        exact G.plane.2.1 a b c hab (fun h => hwu (by rw [h])) (fun h => hwv (by rw [h])) hz0
  · -- two edges meet only in common endpoints
    rintro u v x y - - r1 r2 hne z hz1 hz2
    rcases r1 with ⟨s, i, t, rfl, rfl⟩ | ⟨i, a, b, rfl, rfl, hab⟩ <;>
      rcases r2 with ⟨s', i', t', rfl, rfl⟩ | ⟨i', a', b', rfl, rfl, hab'⟩
    · -- fan / fan
      simp only [posT_inl, posT_bv, Φ_term] at hz1 hz2 ⊢
      have hne' : s = s' → yT k i t ≠ yT k i' t' := by
        rintro rfl h
        obtain ⟨rfl, rfl⟩ := yT_injective hk h
        exact hne rfl
      rcases E1E1 hne' hz1 hz2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inl h1, Or.inl h2⟩
      · exact ⟨Or.inr h1, Or.inr h2⟩
    · -- fan / block
      simp only [posT_inl, posT_bv] at hz1 hz2 ⊢
      exact fan_block hk G hab' hz1 hz2
    · -- block / fan
      simp only [posT_inl, posT_bv] at hz1 hz2 ⊢
      exact (fan_block hk G hab hz2 hz1).symm
    · -- block / block
      simp only [posT_bv] at hz1 hz2 ⊢
      obtain ⟨z0, hz0, rfl⟩ := Φ_seg_preimage i hz1
      obtain ⟨z1, hz1', he⟩ := Φ_seg_preimage i' hz2
      obtain rfl := Φ_block_eq hk (G.seg_mem_Ucl hz1') (G.seg_mem_Ucl hz0) he
      obtain rfl := Φ_injective hk _ he
      have hne' : s(a, b) ≠ s(a', b') := by
        intro h
        apply hne
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have := G.plane.2.2 a b a' b' hab hab' hne' ⟨hz0, hz1'⟩
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
      obtain ⟨h1, h2⟩ := this
      exact ⟨h1.imp (congrArg _) (congrArg _), h2.imp (congrArg _) (congrArg _)⟩
  · -- gadget vertices lie in `U`
    rintro ⟨i, a⟩
    exact Φ_mem_U hk i (G.mem_Ucl a)

theorem good {k : ℕ} (hk : 0 < k) : ∀ j, Good k j
  | 0 => good_zero hk
  | j + 1 => good_succ hk (good hk j)

/-- **`G(D,k)` is planar for all `D` and all `k ≥ 1`**: `posT` is a straight-line plane
drawing. -/
theorem famGraph_planar (D k : ℕ) (hk : 1 ≤ k) : IsPlanar (famGraph D k) :=
  ⟨posT k (D - 1), (good hk (D - 1)).plane⟩

end Bkkp.Sup
