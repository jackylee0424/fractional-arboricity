import PlanarBkkp.Glue
import PlanarBkkp.Planar

/-!
# Gluing preserves straight-line plane drawings

**The frame.** A gadget is drawn with its terminals at `term false = (-1, 0)` and
`term true = (1, 0)` and all inner vertices in the open diamond `U = {|x| + |y| < 1}`
(`GoodD`). Its whole drawing then lies in the closed diamond `Ucl`.

**Lenses.** Copy `e` of the child is drawn as the image of the child's drawing under an
injective affine map `L e` (`Lens.map w = c + w.1 • u + w.2 • v`) with
`L e (term false) = ph a_e`, `L e (term true) = ph b_e`: a thin quadrilateral (the image of
`Ucl`) along the host edge `a_e b_e`.

**`glue_good`.** If the host drawing is plane, each lens meets the host drawing only where it
must (`L1`: host vertices only at its two corners `a_e`, `b_e`; `L2`: other host edges only at
those corners), two lenses meet only at corners (`L3`), and lenses map `U` into `U`, then the
composite drawing is plane and in the frame. The proof is a case analysis over the kinds of
vertices (host / inner vertex of copy `e`) and of edges (host / edge of copy `e`); inside one
copy everything is pulled back along the injective affine map `L e`.

The lens conditions are checked for concrete hosts from integer certificates (`HostCert.lean`)
through the diamond lemmas `lens_le`, `lens_eq`, `lens_U` (an affine functional that is `≤ 0` at
the four corners of a lens is `≤ 0` on the lens, etc.).
-/

namespace Bkkp.Pl

open Set

/-! ## The frame -/

/-- `±1`. -/
noncomputable def sgn (s : Bool) : ℝ := if s then 1 else -1

/-- The terminal positions `(-1, 0)` and `(1, 0)`. -/
noncomputable def term (s : Bool) : ℝ × ℝ := (sgn s, 0)

/-- The open diamond `|x| + |y| < 1`. -/
def U : Set (ℝ × ℝ) := {z | z.1 + z.2 < 1 ∧ z.1 - z.2 < 1 ∧ -z.1 + z.2 < 1 ∧ -z.1 - z.2 < 1}

/-- The closed diamond `|x| + |y| ≤ 1`. -/
def Ucl : Set (ℝ × ℝ) := {z | z.1 + z.2 ≤ 1 ∧ z.1 - z.2 ≤ 1 ∧ -z.1 + z.2 ≤ 1 ∧ -z.1 - z.2 ≤ 1}

lemma U_subset_Ucl : U ⊆ Ucl := fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩

lemma term_not_mem_U (s : Bool) : term s ∉ U := by
  cases s <;> simp [term, sgn, U]

lemma term_mem_Ucl (s : Bool) : term s ∈ Ucl := by
  cases s <;> simp [term, sgn, Ucl] <;> norm_num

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

/-! ## Diamond lemmas for affine functions `a0 + a1 w.1 + a2 w.2` -/

lemma quad_le {a0 A B p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ha0 : a0 ≤ 0)
    (hA : A ≤ 0) (hB : B ≤ 0) : (1 - p - q) * a0 + p * A + q * B ≤ 0 := by
  have h1 : 0 ≤ 1 - p - q := by linarith
  nlinarith [mul_nonneg h1 (neg_nonneg.2 ha0), mul_nonneg hp (neg_nonneg.2 hA),
    mul_nonneg hq (neg_nonneg.2 hB)]

lemma quad_eq {a0 A B p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ha0 : a0 < 0)
    (hA : A ≤ 0) (hB : B < 0) (h : 0 ≤ (1 - p - q) * a0 + p * A + q * B) : q = 0 ∧ p = 1 := by
  have h1 : 0 ≤ 1 - p - q := by linarith
  have t1 : (1 - p - q) * a0 ≤ 0 := by nlinarith [mul_nonneg h1 (neg_nonneg.2 ha0.le)]
  have t2 : p * A ≤ 0 := by nlinarith [mul_nonneg hp (neg_nonneg.2 hA)]
  have t3 : q * B ≤ 0 := by nlinarith [mul_nonneg hq (neg_nonneg.2 hB.le)]
  have e1 : (1 - p - q) * a0 = 0 := by linarith
  have e3 : q * B = 0 := by linarith
  rcases mul_eq_zero.1 e1 with e1 | e1
  · rcases mul_eq_zero.1 e3 with e3 | e3
    · exact ⟨e3, by linarith⟩
    · exact absurd e3 hB.ne
  · exact absurd e1 ha0.ne

lemma quad_lt {a0 A B p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1) (ha0 : a0 < 0)
    (hA : A ≤ 0) (hB : B ≤ 0) : (1 - p - q) * a0 + p * A + q * B < 0 := by
  have h1 : 0 < 1 - p - q := by linarith
  nlinarith [mul_pos h1 (neg_pos.2 ha0), mul_nonneg hp (neg_nonneg.2 hA),
    mul_nonneg hq (neg_nonneg.2 hB)]

/-- An affine function that is `≤ 0` at the four corners is `≤ 0` on the closed diamond. -/
lemma dia_le {a0 a1 a2 : ℝ} (h1 : a0 + a1 ≤ 0) (h2 : a0 - a1 ≤ 0) (h3 : a0 + a2 ≤ 0)
    (h4 : a0 - a2 ≤ 0) {w : ℝ × ℝ} (hw : w ∈ Ucl) : a0 + a1 * w.1 + a2 * w.2 ≤ 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := hw
  have ha0 : a0 ≤ 0 := by linarith
  rcases le_total 0 w.1 with p1 | p1 <;> rcases le_total 0 w.2 with p2 | p2
  · have := quad_le p1 p2 (by linarith) ha0 h1 h3; linarith [this]
  · have := quad_le p1 (neg_nonneg.2 p2) (by linarith) ha0 h1 h4; nlinarith [this]
  · have := quad_le (neg_nonneg.2 p1) p2 (by linarith) ha0 h2 h3; nlinarith [this]
  · have := quad_le (neg_nonneg.2 p1) (neg_nonneg.2 p2) (by linarith) ha0 h2 h4; nlinarith [this]

/-- If moreover it is `< 0` at the corners `(0, ±1)`, it vanishes on the closed diamond only at
`(±1, 0)`. -/
lemma dia_eq {a0 a1 a2 : ℝ} (h1 : a0 + a1 ≤ 0) (h2 : a0 - a1 ≤ 0) (h3 : a0 + a2 < 0)
    (h4 : a0 - a2 < 0) {w : ℝ × ℝ} (hw : w ∈ Ucl) (hg : 0 ≤ a0 + a1 * w.1 + a2 * w.2) :
    ∃ t, w = term t := by
  obtain ⟨c1, c2, c3, c4⟩ := hw
  have ha0 : a0 < 0 := by linarith
  have key : w.2 = 0 ∧ (w.1 = 1 ∨ w.1 = -1) := by
    rcases le_total 0 w.1 with p1 | p1 <;> rcases le_total 0 w.2 with p2 | p2
    · obtain ⟨e1, e2⟩ := quad_eq p1 p2 (by linarith) ha0 h1 h3 (by linarith)
      exact ⟨e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := quad_eq p1 (neg_nonneg.2 p2) (by linarith) ha0 h1 h4 (by nlinarith)
      exact ⟨by linarith, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := quad_eq (neg_nonneg.2 p1) p2 (by linarith) ha0 h2 h3 (by nlinarith)
      exact ⟨e1, Or.inr (by linarith)⟩
    · obtain ⟨e1, e2⟩ := quad_eq (neg_nonneg.2 p1) (neg_nonneg.2 p2) (by linarith) ha0 h2 h4
        (by nlinarith)
      exact ⟨by linarith, Or.inr (by linarith)⟩
  obtain ⟨e2, e1 | e1⟩ := key
  · exact ⟨true, Prod.ext (by simp [term, sgn, e1]) (by simp [term, e2])⟩
  · exact ⟨false, Prod.ext (by simp [term, sgn, e1]) (by simp [term, e2])⟩

/-- `≤ 0` at the corners and `< 0` at the centre: `< 0` on the open diamond. -/
lemma dia_lt {a0 a1 a2 : ℝ} (h1 : a0 + a1 ≤ 0) (h2 : a0 - a1 ≤ 0) (h3 : a0 + a2 ≤ 0)
    (h4 : a0 - a2 ≤ 0) (h0 : a0 < 0) {w : ℝ × ℝ} (hw : w ∈ U) : a0 + a1 * w.1 + a2 * w.2 < 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := hw
  rcases le_total 0 w.1 with p1 | p1 <;> rcases le_total 0 w.2 with p2 | p2
  · have := quad_lt p1 p2 (by linarith) h0 h1 h3; linarith [this]
  · have := quad_lt p1 (neg_nonneg.2 p2) (by linarith) h0 h1 h4; nlinarith [this]
  · have := quad_lt (neg_nonneg.2 p1) p2 (by linarith) h0 h2 h3; nlinarith [this]
  · have := quad_lt (neg_nonneg.2 p1) (neg_nonneg.2 p2) (by linarith) h0 h2 h4; nlinarith [this]

/-! ## Lenses -/

/-- An affine map `w ↦ c + w.1 • u + w.2 • v` of the frame. -/
structure Lens where
  c : ℝ × ℝ
  u : ℝ × ℝ
  v : ℝ × ℝ

/-- The map. -/
def Lens.map (L : Lens) (w : ℝ × ℝ) : ℝ × ℝ :=
  (L.c.1 + w.1 * L.u.1 + w.2 * L.v.1, L.c.2 + w.1 * L.u.2 + w.2 * L.v.2)

/-- Its determinant. -/
def Lens.det (L : Lens) : ℝ := L.u.1 * L.v.2 - L.u.2 * L.v.1

lemma Lens.map_injective {L : Lens} (h : L.det ≠ 0) : Function.Injective L.map := by
  intro w w' e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Lens.map] at e1 e2
  have k1 : (w.1 - w'.1) * L.det = 0 := by
    simp only [Lens.det]; linear_combination L.v.2 * e1 - L.v.1 * e2
  have k2 : (w.2 - w'.2) * L.det = 0 := by
    simp only [Lens.det]; linear_combination L.u.1 * e2 - L.u.2 * e1
  rcases mul_eq_zero.1 k1 with k1 | k1
  · rcases mul_eq_zero.1 k2 with k2 | k2
    · exact Prod.ext (by linarith) (by linarith)
    · exact absurd k2 h
  · exact absurd k1 h

lemma Lens.map_seg (L : Lens) {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) :
    L.map z ∈ segment ℝ (L.map a) (L.map b) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  refine ⟨s, t, hs, ht, hst, Prod.ext ?_ ?_⟩ <;>
  · simp only [Lens.map, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    obtain rfl : s = 1 - t := by linarith
    ring

lemma Lens.seg_preimage (L : Lens) {a b z : ℝ × ℝ} (h : z ∈ segment ℝ (L.map a) (L.map b)) :
    ∃ z0 ∈ segment ℝ a b, L.map z0 = z := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  refine ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, Prod.ext ?_ ?_⟩ <;>
  · simp only [Lens.map, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    obtain rfl : s = 1 - t := by linarith
    ring

/-- An affine functional `α z.1 + β z.2 + γ`. -/
def lin (α β γ : ℝ) (z : ℝ × ℝ) : ℝ := α * z.1 + β * z.2 + γ

lemma lin_map (α β γ : ℝ) (L : Lens) (w : ℝ × ℝ) :
    lin α β γ (L.map w) = lin α β γ L.c + (α * L.u.1 + β * L.u.2) * w.1 +
      (α * L.v.1 + β * L.v.2) * w.2 := by
  simp only [lin, Lens.map]; ring

lemma lin_map_corner (α β γ : ℝ) (L : Lens) :
    lin α β γ (L.map (1, 0)) = lin α β γ L.c + (α * L.u.1 + β * L.u.2) ∧
    lin α β γ (L.map (-1, 0)) = lin α β γ L.c - (α * L.u.1 + β * L.u.2) ∧
    lin α β γ (L.map (0, 1)) = lin α β γ L.c + (α * L.v.1 + β * L.v.2) ∧
    lin α β γ (L.map (0, -1)) = lin α β γ L.c - (α * L.v.1 + β * L.v.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lin_map] <;> ring

/-- **A functional `≤ 0` at the four corners of a lens is `≤ 0` on the lens.** -/
lemma lens_le {α β γ : ℝ} {L : Lens} (h1 : lin α β γ (L.map (1, 0)) ≤ 0)
    (h2 : lin α β γ (L.map (-1, 0)) ≤ 0) (h3 : lin α β γ (L.map (0, 1)) ≤ 0)
    (h4 : lin α β γ (L.map (0, -1)) ≤ 0) {w : ℝ × ℝ} (hw : w ∈ Ucl) :
    lin α β γ (L.map w) ≤ 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := lin_map_corner α β γ L
  rw [lin_map]
  exact dia_le (by linarith) (by linarith) (by linarith) (by linarith) hw

/-- **`≤ 0` at the terminal corners and `< 0` at the side corners: on the lens the functional
is `≥ 0` only at the terminal corners.** -/
lemma lens_eq {α β γ : ℝ} {L : Lens} (h1 : lin α β γ (L.map (1, 0)) ≤ 0)
    (h2 : lin α β γ (L.map (-1, 0)) ≤ 0) (h3 : lin α β γ (L.map (0, 1)) < 0)
    (h4 : lin α β γ (L.map (0, -1)) < 0) {w : ℝ × ℝ} (hw : w ∈ Ucl)
    (hg : 0 ≤ lin α β γ (L.map w)) : ∃ t, w = term t := by
  obtain ⟨k1, k2, k3, k4⟩ := lin_map_corner α β γ L
  rw [lin_map] at hg
  exact dia_eq (by linarith) (by linarith) (by linarith) (by linarith) hw hg

/-- `≤ 0` at the corners and `< 0` at the centre: `< 0` on the image of `U`. -/
lemma lens_lt {α β γ : ℝ} {L : Lens} (h1 : lin α β γ (L.map (1, 0)) ≤ 0)
    (h2 : lin α β γ (L.map (-1, 0)) ≤ 0) (h3 : lin α β γ (L.map (0, 1)) ≤ 0)
    (h4 : lin α β γ (L.map (0, -1)) ≤ 0) (h0 : lin α β γ L.c < 0) {w : ℝ × ℝ} (hw : w ∈ U) :
    lin α β γ (L.map w) < 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := lin_map_corner α β γ L
  rw [lin_map]
  exact dia_lt (by linarith) (by linarith) (by linarith) (by linarith) h0 hw

/-- A functional `≥ 0` at both ends of a segment is `≥ 0` on it. -/
lemma lin_seg_nonneg {α β γ : ℝ} {p q z : ℝ × ℝ} (hp : 0 ≤ lin α β γ p) (hq : 0 ≤ lin α β γ q)
    (hz : z ∈ segment ℝ p q) : 0 ≤ lin α β γ z := by
  obtain ⟨τ, h0, h1, e1, e2⟩ := seg_param hz
  have : lin α β γ z = τ * lin α β γ p + (1 - τ) * lin α β γ q := by
    simp only [lin, e1, e2]; ring
  rw [this]
  have : 0 ≤ 1 - τ := by linarith
  positivity

/-! ## Plane drawings from oriented edges (copied from `supremum/lean/SupBkkp/Drawing.lean`) -/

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

/-! ## Gadget drawings -/

/-- A gadget drawing in the frame: plane, terminals at `term`, inner vertices in `U`, and the
terminal edge present. -/
structure GoodD {C : Type} (G : SimpleGraph (Bool ⊕ C)) (p : Bool ⊕ C → ℝ × ℝ) : Prop where
  plane : IsPlaneDrawing G p
  term_pos : ∀ b, p (.inl b) = term b
  inner : ∀ c, p (.inr c) ∈ U
  adj01 : G.Adj (.inl false) (.inl true)

lemma GoodD.mem_Ucl {C : Type} {G : SimpleGraph (Bool ⊕ C)} {p : Bool ⊕ C → ℝ × ℝ}
    (hG : GoodD G p) (x : Bool ⊕ C) : p x ∈ Ucl := by
  rcases x with b | c
  · rw [hG.term_pos]; exact term_mem_Ucl b
  · exact U_subset_Ucl (hG.inner c)

lemma GoodD.seg_Ucl {C : Type} {G : SimpleGraph (Bool ⊕ C)} {p : Bool ⊕ C → ℝ × ℝ}
    (hG : GoodD G p) {a b : Bool ⊕ C} {z : ℝ × ℝ} (hz : z ∈ segment ℝ (p a) (p b)) : z ∈ Ucl :=
  seg_subset_Ucl (hG.mem_Ucl a) (hG.mem_Ucl b) hz

/-- A vertex on an edge is an endpoint. -/
lemma GoodD.vert_on_edge {C : Type} {G : SimpleGraph (Bool ⊕ C)} {p : Bool ⊕ C → ℝ × ℝ}
    (hG : GoodD G p) {a b x : Bool ⊕ C} (hab : G.Adj a b) (hx : p x ∈ segment ℝ (p a) (p b)) :
    x = a ∨ x = b := by
  by_contra h
  push Not at h
  exact hG.plane.2.1 a b x hab h.1 h.2 hx

/-- The terminal point `term t` on an edge: `inl t` is an endpoint. -/
lemma GoodD.term_on_edge {C : Type} {G : SimpleGraph (Bool ⊕ C)} {p : Bool ⊕ C → ℝ × ℝ}
    (hG : GoodD G p) {a b : Bool ⊕ C} (hab : G.Adj a b) {t : Bool}
    (hx : term t ∈ segment ℝ (p a) (p b)) : Sum.inl t = a ∨ Sum.inl t = b := by
  rw [← hG.term_pos t] at hx
  exact hG.vert_on_edge hab hx

/-! ## The composite drawing -/

/-- The host vertex at end `t` of glued edge `e`. -/
def hend {m r : ℕ} (he : Fin r → Fin (m + 2) × Fin (m + 2)) (e : Fin r) (t : Bool) : Fin (m + 2) :=
  if t then (he e).2 else (he e).1

lemma cemb_inl {m r : ℕ} {C : Type} (he : Fin r → Fin (m + 2) × Fin (m + 2)) (e : Fin r)
    (t : Bool) : cemb (C := C) he e (.inl t) = hemb m r C (hend he e t) := by
  cases t <;> rfl

/-- Hypotheses on a host drawing `ph` with lenses `L` along the glued edges. -/
structure HostDraw {m r : ℕ} (H : SimpleGraph (Fin (m + 2))) (he : Fin r → Fin (m + 2) × Fin (m + 2))
    (ph : Fin (m + 2) → ℝ × ℝ) (L : Fin r → Lens) : Prop where
  plane : IsPlaneDrawing H ph
  pos0 : ph 0 = term false
  pos1 : ph 1 = term true
  inner : ∀ i : Fin m, ph ⟨i.val + 2, by omega⟩ ∈ U
  adj01 : H.Adj 0 1
  adj : ∀ e, H.Adj (he e).1 (he e).2
  corner : ∀ e t, (L e).map (term t) = ph (hend he e t)
  det : ∀ e, (L e).det ≠ 0
  lensU : ∀ e, ∀ w ∈ U, (L e).map w ∈ U
  L1 : ∀ e (h : Fin (m + 2)), ∀ w ∈ Ucl, (L e).map w = ph h → ∃ t, h = hend he e t
  L2 : ∀ e (h1 h2 : Fin (m + 2)), H.Adj h1 h2 → s(h1, h2) ≠ s((he e).1, (he e).2) →
    ∀ w ∈ Ucl, (L e).map w ∈ segment ℝ (ph h1) (ph h2) → ∃ t, w = term t
  L3 : ∀ e f, e ≠ f → ∀ w ∈ Ucl, ∀ w' ∈ Ucl, (L e).map w = (L f).map w' → ∃ t, w = term t

/-- The composite drawing. -/
noncomputable def gpos {m r : ℕ} {C : Type} (ph : Fin (m + 2) → ℝ × ℝ) (L : Fin r → Lens)
    (pc : Bool ⊕ C → ℝ × ℝ) : Bool ⊕ GlueV m r C → ℝ × ℝ
  | .inl b => term b
  | .inr (.inl i) => ph ⟨i.val + 2, by omega⟩
  | .inr (.inr (e, c)) => (L e).map (pc (.inr c))

section compose

variable {m r : ℕ} {C : Type} {H : SimpleGraph (Fin (m + 2))}
  {he : Fin r → Fin (m + 2) × Fin (m + 2)} {ph : Fin (m + 2) → ℝ × ℝ} {L : Fin r → Lens}
  {Gc : SimpleGraph (Bool ⊕ C)} {pc : Bool ⊕ C → ℝ × ℝ}

lemma gpos_hemb (hH : HostDraw H he ph L) (a : Fin (m + 2)) :
    gpos ph L pc (hemb m r C a) = ph a := by
  unfold hemb
  split_ifs with h0 h1
  · have : a = 0 := Fin.ext h0
    subst this; simp [gpos, hH.pos0]
  · have : a = 1 := Fin.ext (by simp [h1])
    subst this; simp [gpos, hH.pos1]
  · simp only [gpos]
    congr 1
    exact Fin.ext (by simp; omega)

lemma gpos_cemb (hH : HostDraw H he ph L) (hc : GoodD Gc pc) (e : Fin r) (a : Bool ⊕ C) :
    gpos ph L pc (cemb he e a) = (L e).map (pc a) := by
  rcases a with t | c
  · rw [cemb_inl, gpos_hemb hH, hc.term_pos, hH.corner]
  · rfl

lemma hend_ne (hH : HostDraw H he ph L) (e : Fin r) : (he e).1 ≠ (he e).2 := (hH.adj e).ne

/-- Every composite vertex is a host vertex or an inner vertex of a copy. -/
lemma vert_cases (x : Bool ⊕ GlueV m r C) :
    (∃ a, x = hemb m r C a) ∨ ∃ e c, x = .inr (.inr (e, c)) := by
  rcases x with b | (i | ⟨e, c⟩)
  · left; cases b
    · exact ⟨0, (hemb_zero m r C).symm⟩
    · exact ⟨1, (hemb_one m r C).symm⟩
  · left; exact ⟨⟨i.val + 2, by omega⟩, (hemb_inner m r C i).symm⟩
  · right; exact ⟨e, c, rfl⟩

/-- A point of lens `e` that is a host vertex is a terminal corner. -/
lemma lens_host (hH : HostDraw H he ph L) {e : Fin r} {w : ℝ × ℝ} (hw : w ∈ Ucl)
    {h : Fin (m + 2)} (hwh : (L e).map w = ph h) : ∃ t, w = term t ∧ h = hend he e t := by
  obtain ⟨t, rfl⟩ := hH.L1 e h w hw hwh
  refine ⟨t, (L e).map_injective (hH.det e) ?_, rfl⟩
  rw [hwh, hH.corner]

/-- The host edge `a_e b_e` is the image of the terminal segment. -/
lemma seg_hostedge (hH : HostDraw H he ph L) (e : Fin r) {a b : Fin (m + 2)}
    (hab : s(a, b) = s((he e).1, (he e).2)) :
    segment ℝ (ph a) (ph b) = segment ℝ ((L e).map (term false)) ((L e).map (term true)) := by
  rw [hH.corner, hH.corner]
  simp only [hend, Bool.false_eq_true, if_false, if_true]
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ _ _

/-- The oriented edges of the composite: host edges, and child edges with an inner end. -/
def gR (H : SimpleGraph (Fin (m + 2))) (he : Fin r → Fin (m + 2) × Fin (m + 2))
    (Gc : SimpleGraph (Bool ⊕ C)) (x y : Bool ⊕ GlueV m r C) : Prop :=
  (∃ a b, H.Adj a b ∧ x = hemb m r C a ∧ y = hemb m r C b) ∨
  (∃ e a b, Gc.Adj a b ∧ ¬ (a.isLeft ∧ b.isLeft) ∧ x = cemb he e a ∧ y = cemb he e b)

lemma gR_of_adj (hH : HostDraw H he ph L) (x y : Bool ⊕ GlueV m r C)
    (h : (glue H he Gc).Adj x y) : gR H he Gc x y ∨ gR H he Gc y x := by
  have key : ∀ x y, glueRel H he Gc x y → gR H he Gc x y ∨ gR H he Gc y x := by
    rintro x y (⟨a, b, hab, rfl, rfl⟩ | ⟨e, a, b, hab, rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨a, b, hab, rfl, rfl⟩)
    · by_cases hl : a.isLeft ∧ b.isLeft
      · obtain ⟨ha, hb⟩ := hl
        rcases a with s | c
        · rcases b with t | c'
          · rw [cemb_inl, cemb_inl]
            have hst : s ≠ t := fun h' => hab.ne (by rw [h'])
            cases s <;> cases t
            · exact absurd rfl hst
            · exact Or.inl (Or.inl ⟨_, _, hH.adj e, rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨_, _, hH.adj e, rfl, rfl⟩)
            · exact absurd rfl hst
          · simp at hb
        · simp at ha
      · exact Or.inl (Or.inr ⟨e, a, b, hab, hl, rfl, rfl⟩)
  rcases h.2 with h' | h'
  · exact key x y h'
  · exact (key y x h').symm

/-- Injectivity of the composite drawing. -/
lemma gpos_injective (hH : HostDraw H he ph L) (hc : GoodD Gc pc) :
    Function.Injective (gpos ph L pc) := by
  -- a host vertex is not an inner vertex of a copy
  have hv : ∀ (a : Fin (m + 2)) (e : Fin r) (c : C),
      gpos ph L pc (hemb m r C a) ≠ gpos ph L pc (.inr (.inr (e, c))) := by
    intro a e c h
    rw [gpos_hemb hH] at h
    obtain ⟨t, ht, -⟩ := lens_host hH (U_subset_Ucl (hc.inner c)) h.symm
    exact term_not_mem_U t (ht ▸ hc.inner c)
  intro x y h
  rcases vert_cases (C := C) x with ⟨a, rfl⟩ | ⟨e, c, rfl⟩ <;>
    rcases vert_cases (C := C) y with ⟨b, rfl⟩ | ⟨f, c', rfl⟩
  · rw [gpos_hemb hH, gpos_hemb hH] at h; rw [hH.plane.1 h]
  · exact absurd h (hv a f c')
  · exact absurd h.symm (hv b e c)
  · simp only [gpos] at h
    by_cases hef : e = f
    · subst hef
      have := hc.plane.1 ((L e).map_injective (hH.det e) h)
      rw [Sum.inr.inj this]
    · obtain ⟨t, ht⟩ := hH.L3 e f hef _ (U_subset_Ucl (hc.inner c)) _
        (U_subset_Ucl (hc.inner c')) h
      exact absurd (ht ▸ hc.inner c) (term_not_mem_U t)

/-- No vertex on a non-incident oriented edge. -/
lemma gpos_vert (hH : HostDraw H he ph L) (hc : GoodD Gc pc) (u v w : Bool ⊕ GlueV m r C)
    (huv : gR H he Gc u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    gpos ph L pc w ∉ segment ℝ (gpos ph L pc u) (gpos ph L pc v) := by
  intro hw
  rcases huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨e, a, b, hab, hnl, rfl, rfl⟩
  · rw [gpos_hemb hH, gpos_hemb hH] at hw
    rcases vert_cases (C := C) w with ⟨h, rfl⟩ | ⟨e, c, rfl⟩
    · rw [gpos_hemb hH] at hw
      exact hH.plane.2.1 a b h hab (fun h' => hwu (by rw [h'])) (fun h' => hwv (by rw [h'])) hw
    · simp only [gpos] at hw
      by_cases hs : s(a, b) = s((he e).1, (he e).2)
      · rw [seg_hostedge hH e hs] at hw
        obtain ⟨z0, hz0, he0⟩ := (L e).seg_preimage hw
        have := (L e).map_injective (hH.det e) he0
        rw [this, ← hc.term_pos, ← hc.term_pos] at hz0
        rcases hc.vert_on_edge hc.adj01 hz0 with h' | h' <;> simp at h'
      · obtain ⟨t, ht⟩ := hH.L2 e a b hab hs _ (U_subset_Ucl (hc.inner c)) hw
        exact term_not_mem_U t (ht ▸ hc.inner c)
  · rw [gpos_cemb hH hc, gpos_cemb hH hc] at hw
    obtain ⟨z0, hz0, he0⟩ := (L e).seg_preimage hw
    rcases vert_cases (C := C) w with ⟨h, rfl⟩ | ⟨f, c, rfl⟩
    · rw [gpos_hemb hH] at he0
      obtain ⟨t, rfl, rfl⟩ := lens_host hH (hc.seg_Ucl hz0) he0
      rcases hc.term_on_edge hab hz0 with h' | h'
      · exact hwu (by rw [← h', cemb_inl])
      · exact hwv (by rw [← h', cemb_inl])
    · simp only [gpos] at he0
      by_cases hef : f = e
      · subst hef
        have := (L f).map_injective (hH.det f) he0
        rw [this] at hz0
        rcases hc.vert_on_edge hab hz0 with h' | h'
        · exact hwu (by rw [← h']; rfl)
        · exact hwv (by rw [← h']; rfl)
      · obtain ⟨t', ht'⟩ := hH.L3 f e hef _ (U_subset_Ucl (hc.inner c)) _ (hc.seg_Ucl hz0)
          he0.symm
        exact term_not_mem_U t' (ht' ▸ hc.inner c)

/-- A host edge and a child edge meet only in common endpoints. -/
lemma gpos_host_child (hH : HostDraw H he ph L) (hc : GoodD Gc pc) {a b : Fin (m + 2)}
    (hab : H.Adj a b) {e : Fin r} {a' b' : Bool ⊕ C} (hab' : Gc.Adj a' b')
    (hnl : ¬ (a'.isLeft ∧ b'.isLeft)) {z : ℝ × ℝ} (hz1 : z ∈ segment ℝ (ph a) (ph b))
    (hz2 : z ∈ segment ℝ ((L e).map (pc a')) ((L e).map (pc b'))) :
    (z = ph a ∨ z = ph b) ∧ (z = (L e).map (pc a') ∨ z = (L e).map (pc b')) := by
  obtain ⟨z0, hz0, rfl⟩ := (L e).seg_preimage hz2
  by_cases hs : s(a, b) = s((he e).1, (he e).2)
  · have hz1' := hz1
    rw [seg_hostedge hH e hs] at hz1'
    obtain ⟨z1, hz1'', he1⟩ := (L e).seg_preimage hz1'
    have := (L e).map_injective (hH.det e) he1
    subst this
    rw [← hc.term_pos, ← hc.term_pos] at hz1''
    have hne : s(a', b') ≠ s(Sum.inl false, Sum.inl true) := by
      intro h'
      apply hnl
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have := hc.plane.2.2 a' b' _ _ hab' hc.adj01 hne ⟨hz0, hz1''⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    obtain ⟨h1, h2⟩ := this
    refine ⟨?_, h1.imp (congrArg _) (congrArg _)⟩
    rw [hc.term_pos, hc.term_pos] at h2
    have hpa : ∀ t, (L e).map (term t) = ph (hend he e t) := hH.corner e
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h2 with h2 | h2
      · left; rw [h2, hpa]; rfl
      · right; rw [h2, hpa]; rfl
    · rcases h2 with h2 | h2
      · right; rw [h2, hpa]; rfl
      · left; rw [h2, hpa]; rfl
  · obtain ⟨t, rfl⟩ := hH.L2 e a b hab hs _ (hc.seg_Ucl hz0) hz1
    have hcor := hH.corner e t
    refine ⟨?_, ?_⟩
    · rw [hcor] at hz1 ⊢
      by_contra hc'
      push Not at hc'
      exact hH.plane.2.1 a b _ hab (fun h' => hc'.1 (by rw [h'])) (fun h' => hc'.2 (by rw [h']))
        hz1
    · rcases hc.term_on_edge hab' hz0 with h' | h'
      · left; rw [← h', hc.term_pos]
      · right; rw [← h', hc.term_pos]

/-- Two oriented edges meet only in common endpoints. -/
lemma gpos_int (hH : HostDraw H he ph L) (hc : GoodD Gc pc) (u v x y : Bool ⊕ GlueV m r C)
    (huv : gR H he Gc u v) (hxy : gR H he Gc x y) (hne : s(u, v) ≠ s(x, y)) (z : ℝ × ℝ)
    (hz1 : z ∈ segment ℝ (gpos ph L pc u) (gpos ph L pc v))
    (hz2 : z ∈ segment ℝ (gpos ph L pc x) (gpos ph L pc y)) :
    (z = gpos ph L pc u ∨ z = gpos ph L pc v) ∧ (z = gpos ph L pc x ∨ z = gpos ph L pc y) := by
  rcases huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨e, a, b, hab, hnl, rfl, rfl⟩ <;>
    rcases hxy with ⟨a', b', hab', rfl, rfl⟩ | ⟨f, a', b', hab', hnl', rfl, rfl⟩
  · -- host / host
    simp only [gpos_hemb hH] at hz1 hz2 ⊢
    have hne' : s(a, b) ≠ s(a', b') := by
      intro h'; apply hne
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have := hH.plane.2.2 a b a' b' hab hab' hne' ⟨hz1, hz2⟩
    simpa only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] using this
  · -- host / child
    simp only [gpos_hemb hH, gpos_cemb hH hc] at hz1 hz2 ⊢
    exact gpos_host_child hH hc hab hab' hnl' hz1 hz2
  · -- child / host
    simp only [gpos_hemb hH, gpos_cemb hH hc] at hz1 hz2 ⊢
    exact (gpos_host_child hH hc hab' hab hnl hz2 hz1).symm
  · -- child / child
    simp only [gpos_cemb hH hc] at hz1 hz2 ⊢
    obtain ⟨z0, hz0, rfl⟩ := (L e).seg_preimage hz1
    obtain ⟨z1, hz1', he1⟩ := (L f).seg_preimage hz2
    by_cases hef : e = f
    · subst hef
      have := (L e).map_injective (hH.det e) he1
      subst this
      have hne' : s(a, b) ≠ s(a', b') := by
        intro h'; apply hne
        rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have := hc.plane.2.2 a b a' b' hab hab' hne' ⟨hz0, hz1'⟩
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
      exact ⟨this.1.imp (congrArg _) (congrArg _), this.2.imp (congrArg _) (congrArg _)⟩
    · obtain ⟨t, rfl⟩ := hH.L3 e f hef _ (hc.seg_Ucl hz0) _ (hc.seg_Ucl hz1') he1.symm
      obtain ⟨t', rfl⟩ := hH.L3 f e (Ne.symm hef) _ (hc.seg_Ucl hz1') _ (hc.seg_Ucl hz0) he1
      refine ⟨?_, ?_⟩
      · rcases hc.term_on_edge hab hz0 with h' | h'
        · left; rw [← h', hc.term_pos]
        · right; rw [← h', hc.term_pos]
      · rw [← he1]
        rcases hc.term_on_edge hab' hz1' with h' | h'
        · left; rw [← h', hc.term_pos]
        · right; rw [← h', hc.term_pos]

/-- **Gluing preserves good drawings.** -/
theorem glue_good (hH : HostDraw H he ph L) (hc : GoodD Gc pc) :
    GoodD (glue H he Gc) (gpos ph L pc) := by
  refine ⟨isPlaneDrawing_of_oriented _ _ (gR H he Gc) (gR_of_adj hH)
    (gpos_injective hH hc) (fun u v w _ r hwu hwv => gpos_vert hH hc u v w r hwu hwv)
    (fun u v x y _ _ r1 r2 hne z hz1 hz2 => gpos_int hH hc u v x y r1 r2 hne z hz1 hz2),
    fun b => rfl, ?_, ?_⟩
  · rintro (i | ⟨e, c⟩)
    · exact hH.inner i
    · exact hH.lensU e _ (hc.inner c)
  · have := glue_hom_host H he Gc 0 1 hH.adj01
    rwa [hemb_zero, hemb_one] at this

end compose

end Bkkp.Pl
