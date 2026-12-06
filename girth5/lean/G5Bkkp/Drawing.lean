import G5Bkkp.Family

/-!
# Every `G_k` is planar

The drawing `posR`: hub `p` at `(-11, 0)`, hub `q` at `(11, 0)`, and inner vertex `j + 2` of
copy `i` at `bxy j + (0, 11 i)`, where `bxy` is a fixed integer drawing of the 11 inner vertices
of the block in the box `[-10, 10] × [0, 10]`, with `p`'s neighbours (block vertices 3, 5) on the
left side `x = -10`, `q`'s neighbours (2, 4) on the right side `x = 10`, and no inner edge with
both ends on the same side (all kernel-checked, together with the integer plane-drawing
certificate of the inner graph).

* Inner edges of copy `i` stay in the box `[-10, 10] × [11 i, 11 i + 10]`; boxes of different
  copies are disjoint; inside a copy, the translated certificate applies.
* A fan edge of `p` stays in the strip `-11 ≤ x ≤ -10` and meets the line `x = -10` only in
  its inner endpoint; so it meets inner edges only there, fans of `q` never, and two fans of
  `p` only in `p` (the targets have distinct heights on the line `x = -10`). Same for `q`.
-/

namespace Bkkp.G5

open Bkkp Bkkp.Pl

/-! ## The drawing -/

/-- A drawing of the inner vertices `2 … 12` of the block (index `j` is block vertex `j + 2`). -/
def bxy : Fin 11 → ℤ × ℤ := ![(10, 0), (-10, 0), (10, 10), (-10, 10), (1, 5), (6, 3), (-6, 3),
  (6, 7), (-6, 7), (0, 2), (0, 8)]

/-- Integer positions of the vertices of `G_k`. -/
def posZ {k : ℕ} : GV k → ℤ × ℤ
  | .inl b => (if b then 11 else -11, 0)
  | .inr (i, j) => ((bxy j).1, (bxy j).2 + 11 * (i : ℤ))

/-- The drawing of `G_k`. -/
noncomputable def posR {k : ℕ} (x : GV k) : ℝ × ℝ := toR (posZ x)

/-- The inner graph of the block, on `Fin 11`. -/
def Hin : SimpleGraph (Fin 11) where
  Adj j j' := B.Adj j.succ.succ j'.succ.succ
  symm _ _ h := h.symm
  loopless := ⟨fun _ h => h.ne rfl⟩

instance : DecidableRel Hin.Adj := fun _ _ => inferInstanceAs (Decidable (B.Adj _ _))

/-! ## Kernel-checked facts about the base drawing -/

theorem bxy_box : ∀ j, -10 ≤ (bxy j).1 ∧ (bxy j).1 ≤ 10 ∧ 0 ≤ (bxy j).2 ∧ (bxy j).2 ≤ 10 := by
  decide +kernel

theorem bxy_inj : ∀ j j', bxy j = bxy j' → j = j' := by decide +kernel

theorem fan_x : ∀ (b : Bool) (j : Fin 11), B.Adj (if b then 1 else 0) j.succ.succ →
    (bxy j).1 = if b then 10 else -10 := by decide +kernel

theorem inner_x : ∀ j j', Hin.Adj j j' →
    ¬ ((bxy j).1 = -10 ∧ (bxy j').1 = -10) ∧ ¬ ((bxy j).1 = 10 ∧ (bxy j').1 = 10) := by
  decide +kernel

theorem base_gen : ∀ j j' l, Hin.Adj j j' → l ≠ j → l ≠ j' → orientZ (bxy j) (bxy j') (bxy l) ≠ 0 := by
  decide +kernel

theorem base_sepB : ∀ j j' l l' : Fin 11, Hin.Adj j j' ∧ Hin.Adj l l' ∧ j ≠ l ∧ j ≠ l' ∧ j' ≠ l ∧
    j' ≠ l' → sepI (bxy j) (bxy j') (bxy l) (bxy l') = true := by
  decide +kernel

theorem base_sep (j j' l l' : Fin 11) (h : Hin.Adj j j') (h' : Hin.Adj l l') (h1 : j ≠ l)
    (h2 : j ≠ l') (h3 : j' ≠ l) (h4 : j' ≠ l') : SepZ (bxy j) (bxy j') (bxy l) (bxy l') :=
  (sepI_iff _ _ _ _).1 (base_sepB j j' l l' ⟨h, h', h1, h2, h3, h4⟩)

/-! ## One copy -/

theorem orientZ_shift (a b c : ℤ × ℤ) (t : ℤ) :
    orientZ (a.1, a.2 + t) (b.1, b.2 + t) (c.1, c.2 + t) = orientZ a b c := by
  simp only [orientZ]; ring

theorem copy_drawing {k : ℕ} (i : Fin k) :
    IsPlaneDrawing Hin (fun j => toR (posZ (.inr (i, j) : GV k))) := by
  refine isPlaneDrawing_of_cert Hin _ ?_ ?_ ?_
  · intro j j' h
    simp only [posZ, Prod.mk.injEq, add_left_inj] at h
    exact bxy_inj j j' (Prod.ext h.1 h.2)
  · intro j j' l h h1 h2
    simp only [posZ]
    rw [orientZ_shift]
    exact base_gen j j' l h h1 h2
  · intro j j' l l' h h' h1 h2 h3 h4
    have := base_sep j j' l l' h h' h1 h2 h3 h4
    simp only [posZ, SepZ, orientZ_shift] at this ⊢
    exact this

/-! ## Coordinates -/

theorem posR_inr {k : ℕ} (i : Fin k) (j : Fin 11) :
    posR (.inr (i, j) : GV k) = (((bxy j).1 : ℝ), ((bxy j).2 : ℝ) + 11 * ((i : ℕ) : ℝ)) := by
  simp [posR, posZ, toR]

theorem posR_inl {k : ℕ} (b : Bool) : posR (.inl b : GV k) = ((if b then 11 else -11 : ℝ), 0) := by
  cases b <;> simp [posR, posZ, toR]

theorem box_R (j : Fin 11) : (-10 : ℝ) ≤ (bxy j).1 ∧ ((bxy j).1 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ (bxy j).2 ∧
    ((bxy j).2 : ℝ) ≤ 10 := by
  obtain ⟨h1, h2, h3, h4⟩ := bxy_box j
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem posZ_inj {k : ℕ} : Function.Injective (posZ (k := k)) := by
  intro u v h
  rcases u with b | ⟨i, j⟩ <;> rcases v with b' | ⟨i', j'⟩
  · cases b <;> cases b' <;> simp_all [posZ]
  · have := (bxy_box j').1; have := (bxy_box j').2.1
    cases b <;> simp [posZ, Prod.ext_iff] at h <;> omega
  · have := (bxy_box j).1; have := (bxy_box j).2.1
    cases b' <;> simp [posZ, Prod.ext_iff] at h <;> omega
  · simp only [posZ, Prod.mk.injEq] at h
    have b1 := bxy_box j; have b2 := bxy_box j'
    have hi : (i : ℕ) = i' := by omega
    have hi' : i = i' := Fin.ext hi
    subst hi'
    have hj : bxy j = bxy j' := Prod.ext h.1 (by omega)
    rw [bxy_inj j j' hj]

theorem posR_inj {k : ℕ} : Function.Injective (posR (k := k)) := by
  intro u v h
  apply posZ_inj
  simp only [posR, toR, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-! ## Segments -/

theorem seg_param {a b z : ℝ × ℝ} (h : z ∈ segment ℝ a b) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ z.1 = τ * a.1 + (1 - τ) * b.1 ∧ z.2 = τ * a.2 + (1 - τ) * b.2 := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := h
  obtain rfl : β = 1 - α := by linarith
  exact ⟨α, hα, by linarith, by simp, by simp⟩

theorem seg_fst {a b z : ℝ × ℝ} (h : z ∈ segment ℝ a b) {lo hi : ℝ} (ha1 : lo ≤ a.1)
    (ha2 : a.1 ≤ hi) (hb1 : lo ≤ b.1) (hb2 : b.1 ≤ hi) : lo ≤ z.1 ∧ z.1 ≤ hi := by
  obtain ⟨τ, h0, h1, e1, -⟩ := seg_param h
  rw [e1]
  constructor <;> nlinarith

theorem seg_snd {a b z : ℝ × ℝ} (h : z ∈ segment ℝ a b) {lo hi : ℝ} (ha1 : lo ≤ a.2)
    (ha2 : a.2 ≤ hi) (hb1 : lo ≤ b.2) (hb2 : b.2 ≤ hi) : lo ≤ z.2 ∧ z.2 ≤ hi := by
  obtain ⟨τ, h0, h1, -, e2⟩ := seg_param h
  rw [e2]
  constructor <;> nlinarith

/-- On a segment with both ends at `x ≥ c`, a point at `x = c` is the end `b` if `a.1 ≠ c`. -/
theorem seg_lo {a b z : ℝ × ℝ} (h : z ∈ segment ℝ a b) {c : ℝ} (ha : c ≤ a.1) (hb : c ≤ b.1)
    (hz : z.1 = c) (hac : a.1 ≠ c) : z = b := by
  obtain ⟨τ, h0, h1, e1, e2⟩ := seg_param h
  have ha' : c < a.1 := lt_of_le_of_ne ha (Ne.symm hac)
  have hτ : τ = 0 := by
    by_contra hτ
    have : 0 < τ := lt_of_le_of_ne h0 (Ne.symm hτ)
    nlinarith
  subst hτ
  exact Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)

theorem seg_hi {a b z : ℝ × ℝ} (h : z ∈ segment ℝ a b) {c : ℝ} (ha : a.1 ≤ c) (hb : b.1 ≤ c)
    (hz : z.1 = c) (hac : a.1 ≠ c) : z = b := by
  obtain ⟨τ, h0, h1, e1, e2⟩ := seg_param h
  have ha' : a.1 < c := lt_of_le_of_ne ha hac
  have hτ : τ = 0 := by
    by_contra hτ
    have : 0 < τ := lt_of_le_of_ne h0 (Ne.symm hτ)
    nlinarith
  subst hτ
  exact Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)

/-- Two segments from `h` to two distinct points on a vertical line not through `h` meet only
in `h`. -/
theorem fan_fan {h t t' z : ℝ × ℝ} (ht : t.1 = t'.1) (hh : h.1 ≠ t.1) (htt : t ≠ t')
    (hz : z ∈ segment ℝ h t) (hz' : z ∈ segment ℝ h t') : z = h := by
  obtain ⟨τ, h0, h1, e1, e2⟩ := seg_param hz
  obtain ⟨τ', h0', h1', e1', e2'⟩ := seg_param hz'
  have hτ : τ = τ' := by
    have : (τ - τ') * (h.1 - t.1) = 0 := by rw [ht] at e1 ⊢; nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd (by linarith) hh
  subst hτ
  have hy : t.2 ≠ t'.2 := fun hy => htt (Prod.ext ht hy)
  have : (1 - τ) * (t.2 - t'.2) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h' | h'
  · have : τ = 1 := by linarith
    subst this
    exact Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)
  · exact absurd (by linarith) hy

/-! ## Edges of `G_k` -/

theorem adj_cases {k : ℕ} {u v : GV k} (h : (Gk k).Adj u v) :
    (∃ i j j', u = .inr (i, j) ∧ v = .inr (i, j') ∧ Hin.Adj j j') ∨
    (∃ b i j, B.Adj (if b then 1 else 0) (Fin.succ (Fin.succ j)) ∧
      ((u = .inl b ∧ v = .inr (i, j)) ∨ (u = .inr (i, j) ∧ v = .inl b))) := by
  obtain ⟨h1, h2⟩ := h
  rcases u with b | ⟨i, j⟩ <;> rcases v with b' | ⟨i', j'⟩
  · exfalso
    cases b <;> cases b' <;> simp [loc] at h1
    · exact B_not_adj_01 h1
    · exact B_not_adj_01 h1.symm
  · right
    exact ⟨b, i', j', by cases b <;> exact h1, Or.inl ⟨rfl, rfl⟩⟩
  · right
    exact ⟨b', i, j, by cases b' <;> exact h1.symm, Or.inr ⟨rfl, rfl⟩⟩
  · left
    simp only [sameB, decide_eq_true_eq] at h2
    subst h2
    exact ⟨i, j, j', rfl, rfl, h1⟩

/-- Facts about a fan segment from hub `b` to inner vertex `(i, j)`. -/
theorem fan_seg {k : ℕ} {b : Bool} {i : Fin k} {j : Fin 11}
    (hf : B.Adj (if b then 1 else 0) (Fin.succ (Fin.succ j))) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (posR (.inl b : GV k)) (posR (.inr (i, j)))) :
    (b = false → -11 ≤ z.1 ∧ z.1 ≤ -10 ∧ (z.1 = -10 → z = posR (.inr (i, j) : GV k))) ∧
    (b = true → 10 ≤ z.1 ∧ z.1 ≤ 11 ∧ (z.1 = 10 → z = posR (.inr (i, j) : GV k))) := by
  have hx := fan_x b j hf
  rw [posR_inl, posR_inr] at hz
  rw [posR_inr]
  constructor
  · rintro rfl
    simp only [Bool.false_eq_true, if_false] at hx hz
    have hx' : ((bxy j).1 : ℝ) = -10 := by exact_mod_cast hx
    obtain ⟨h1, h2⟩ := seg_fst hz (lo := -11) (hi := -10) (by norm_num) (by norm_num)
      (by norm_num [hx, hx']) (by norm_num [hx, hx'])
    exact ⟨h1, h2, fun he => seg_hi hz (c := -10) (by norm_num) (by norm_num [hx, hx']) he
      (by norm_num)⟩
  · rintro rfl
    simp only [if_true] at hx hz
    have hx' : ((bxy j).1 : ℝ) = 10 := by exact_mod_cast hx
    obtain ⟨h1, h2⟩ := seg_fst hz (lo := 10) (hi := 11) (by norm_num) (by norm_num)
      (by norm_num [hx, hx']) (by norm_num [hx, hx'])
    exact ⟨h1, h2, fun he => seg_lo hz (c := 10) (by norm_num) (by norm_num [hx, hx']) he
      (by norm_num)⟩

/-- Facts about an inner segment of copy `i`. -/
theorem inner_seg {k : ℕ} {i : Fin k} {j j' : Fin 11} (hjj : Hin.Adj j j') {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (posR (.inr (i, j) : GV k)) (posR (.inr (i, j')))) :
    -10 ≤ z.1 ∧ z.1 ≤ 10 ∧ 11 * ((i : ℕ) : ℝ) ≤ z.2 ∧ z.2 ≤ 11 * ((i : ℕ) : ℝ) + 10 ∧
    (z.1 = -10 ∨ z.1 = 10 → z = posR (.inr (i, j) : GV k) ∨ z = posR (.inr (i, j') : GV k)) := by
  have b1 := box_R j
  have b2 := box_R j'
  obtain ⟨n1, n2⟩ := inner_x j j' hjj
  rw [posR_inr, posR_inr] at hz ⊢
  obtain ⟨x1, x2⟩ := seg_fst hz (lo := -10) (hi := 10) b1.1 b1.2.1 b2.1 b2.2.1
  obtain ⟨y1, y2⟩ := seg_snd hz (lo := 11 * ((i : ℕ) : ℝ)) (hi := 11 * ((i : ℕ) : ℝ) + 10)
    (by dsimp only; linarith [b1.2.2.1]) (by dsimp only; linarith [b1.2.2.2])
    (by dsimp only; linarith [b2.2.2.1]) (by dsimp only; linarith [b2.2.2.2])
  refine ⟨x1, x2, y1, y2, ?_⟩
  rintro (he | he)
  · by_cases ha : ((bxy j).1 : ℝ) = -10
    · have hb : ((bxy j').1 : ℝ) ≠ -10 := fun hb =>
        n1 ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
      left
      rw [segment_symm] at hz
      exact seg_lo hz (c := -10) b2.1 b1.1 he hb
    · right
      exact seg_lo hz (c := -10) b1.1 b2.1 he ha
  · by_cases ha : ((bxy j).1 : ℝ) = 10
    · have hb : ((bxy j').1 : ℝ) ≠ 10 := fun hb =>
        n2 ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
      left
      rw [segment_symm] at hz
      exact seg_hi hz (c := 10) b2.2.1 b1.2.1 he hb
    · right
      exact seg_hi hz (c := 10) b1.2.1 b2.2.1 he ha

theorem copy_eq_of_y {k : ℕ} {i i' : Fin k} {y : ℝ} (h1 : 11 * ((i : ℕ) : ℝ) ≤ y)
    (h2 : y ≤ 11 * ((i : ℕ) : ℝ) + 10) (h3 : 11 * ((i' : ℕ) : ℝ) ≤ y)
    (h4 : y ≤ 11 * ((i' : ℕ) : ℝ) + 10) : i = i' := by
  have a : ((i : ℕ) : ℝ) < (i' : ℕ) + 1 := by linarith
  have b : ((i' : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
  have a' : (i : ℕ) < (i' : ℕ) + 1 := by exact_mod_cast a
  have b' : (i' : ℕ) < (i : ℕ) + 1 := by exact_mod_cast b
  exact Fin.ext (by omega)

/-! ## The three conditions -/

/-- Two edges given in normal form (inner, or fan `hub → inner`). -/
def NormEdge {k : ℕ} (u v : GV k) : Prop :=
  (∃ i j j', u = .inr (i, j) ∧ v = .inr (i, j') ∧ Hin.Adj j j') ∨
  (∃ b i j, B.Adj (if b then 1 else 0) (Fin.succ (Fin.succ j)) ∧ u = .inl b ∧ v = .inr (i, j))

theorem normEdge_of_adj {k : ℕ} {u v : GV k} (h : (Gk k).Adj u v) : NormEdge u v ∨ NormEdge v u := by
  rcases adj_cases h with h | ⟨b, i, j, hf, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨b, i, j, hf, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨b, i, j, hf, rfl, rfl⟩)

/-- Inner edge against fan edge: they meet only in the fan's inner endpoint, which is an end of
the inner edge. -/
theorem meet_inner_fan {k : ℕ} {i : Fin k} {j j' : Fin 11} (hjj : Hin.Adj j j') {b : Bool}
    {i' : Fin k} {l : Fin 11} (hf : B.Adj (if b then 1 else 0) (Fin.succ (Fin.succ l))) {z : ℝ × ℝ}
    (h1 : z ∈ segment ℝ (posR (.inr (i, j) : GV k)) (posR (.inr (i, j'))))
    (h2 : z ∈ segment ℝ (posR (.inl b : GV k)) (posR (.inr (i', l)))) :
    z ∈ ({posR (.inr (i, j) : GV k), posR (.inr (i, j'))} : Set (ℝ × ℝ)) ∩
      {posR (.inl b : GV k), posR (.inr (i', l))} := by
  obtain ⟨x1, x2, -, -, hend⟩ := inner_seg hjj h1
  obtain ⟨f1, f2⟩ := fan_seg hf h2
  cases b
  · obtain ⟨-, a2, a3⟩ := f1 rfl
    have he : z.1 = -10 := le_antisymm a2 x1
    exact ⟨hend (Or.inl he), Or.inr (a3 he)⟩
  · obtain ⟨a1, -, a3⟩ := f2 rfl
    have he : z.1 = 10 := le_antisymm x2 a1
    exact ⟨hend (Or.inr he), Or.inr (a3 he)⟩

theorem meet_norm {k : ℕ} {u v x y : GV k} (huv : NormEdge u v) (hxy : NormEdge x y)
    (hne : s(u, v) ≠ s(x, y)) :
    segment ℝ (posR u) (posR v) ∩ segment ℝ (posR x) (posR y) ⊆
      ({posR u, posR v} : Set (ℝ × ℝ)) ∩ {posR x, posR y} := by
  rintro z ⟨h1, h2⟩
  rcases huv with ⟨i, j, j', rfl, rfl, hjj⟩ | ⟨b, i, j, hf, rfl, rfl⟩ <;>
    rcases hxy with ⟨i', l, l', rfl, rfl, hll⟩ | ⟨b', i', l, hf', rfl, rfl⟩
  · -- inner / inner
    by_cases hii : i = i'
    · subst hii
      have hne' : s(j, j') ≠ s(l, l') := by
        intro h; apply hne
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      exact (copy_drawing i).2.2 j j' l l' hjj hll hne' ⟨h1, h2⟩
    · exfalso
      obtain ⟨-, -, a1, a2, -⟩ := inner_seg hjj h1
      obtain ⟨-, -, b1, b2, -⟩ := inner_seg hll h2
      exact hii (copy_eq_of_y a1 a2 b1 b2)
  · exact meet_inner_fan hjj hf' h1 h2
  · have := meet_inner_fan hll hf h2 h1
    exact ⟨this.2, this.1⟩
  · -- fan / fan
    obtain ⟨f1, f2⟩ := fan_seg hf h1
    obtain ⟨g1, g2⟩ := fan_seg hf' h2
    by_cases hb : b = b'
    · subst hb
      have htt : (.inr (i, j) : GV k) ≠ .inr (i', l) := fun h => hne (by rw [h])
      have hpt : posR (.inr (i, j) : GV k) ≠ posR (.inr (i', l)) := fun h => htt (posR_inj h)
      have hx := fan_x b j hf
      have hx' := fan_x b l hf'
      have hz : z = posR (.inl b : GV k) := by
        refine fan_fan ?_ ?_ hpt h1 h2
        · rw [posR_inr, posR_inr]; simp only; rw [hx, hx']
        · rw [posR_inl, posR_inr]; simp only; rw [hx]; cases b <;> norm_num
      subst hz
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exfalso
      cases b <;> cases b'
      · exact hb rfl
      · linarith [(f1 rfl).2.1, (g2 rfl).1]
      · linarith [(f2 rfl).1, (g1 rfl).2.1]
      · exact hb rfl

theorem not_on_norm {k : ℕ} {u v w : GV k} (huv : NormEdge u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    posR w ∉ segment ℝ (posR u) (posR v) := by
  intro hw
  rcases huv with ⟨i, j, j', rfl, rfl, hjj⟩ | ⟨b, i, j, hf, rfl, rfl⟩
  · obtain ⟨x1, x2, y1, y2, -⟩ := inner_seg hjj hw
    rcases w with b | ⟨i', l⟩
    · rw [posR_inl] at x1 x2
      cases b <;> simp at x1 x2 <;> linarith
    · rw [posR_inr] at x1 x2 y1 y2
      dsimp only at x1 x2 y1 y2
      have b1 := box_R l
      by_cases hii : i' = i
      · subst hii
        have hl : l ≠ j := fun h => hwu (by rw [h])
        have hl' : l ≠ j' := fun h => hwv (by rw [h])
        exact (copy_drawing i').2.1 j j' l hjj hl hl' hw
      · exact hii (copy_eq_of_y (by linarith [b1.2.2.1]) (by linarith [b1.2.2.2]) y1 y2)
  · obtain ⟨f1, f2⟩ := fan_seg hf hw
    rcases w with b'' | ⟨i', l⟩
    · have hb : b'' ≠ b := fun h => hwu (by rw [h])
      cases b <;> cases b''
      · exact hb rfl
      · have := (f1 rfl).2.1; rw [posR_inl] at this; norm_num at this
      · have := (f2 rfl).1; rw [posR_inl] at this; norm_num at this
      · exact hb rfl
    · have b1 := box_R l
      rw [posR_inr] at f1 f2
      cases b
      · obtain ⟨-, a2, a3⟩ := f1 rfl
        have he : ((bxy l).1 : ℝ) = -10 := le_antisymm a2 b1.1
        exact hwv (posR_inj (by rw [posR_inr]; exact a3 he))
      · obtain ⟨a1, -, a3⟩ := f2 rfl
        have he : ((bxy l).1 : ℝ) = 10 := le_antisymm b1.2.1 a1
        exact hwv (posR_inj (by rw [posR_inr]; exact a3 he))

/-- **The drawing of `G_k` is a straight-line plane drawing.** -/
theorem isPlaneDrawing_Gk (k : ℕ) : IsPlaneDrawing (Gk k) posR := by
  refine ⟨posR_inj, ?_, ?_⟩
  · intro u v w huv hwu hwv
    rcases normEdge_of_adj huv with h | h
    · exact not_on_norm h hwu hwv
    · rw [segment_symm ℝ (posR u) (posR v)]; exact not_on_norm h hwv hwu
  · intro u v x y huv hxy hne
    have hne' : s(v, u) ≠ s(x, y) := by rwa [Sym2.eq_swap]
    have hne'' : ∀ a b, s(a, b) ≠ s(x, y) → s(a, b) ≠ s(y, x) := fun a b h => by
      rwa [Sym2.eq_swap (a := y)]
    rcases normEdge_of_adj huv with h1 | h1 <;> rcases normEdge_of_adj hxy with h2 | h2
    · exact meet_norm h1 h2 hne
    · rw [segment_symm ℝ (posR x) (posR y), Set.pair_comm (posR x)]
      exact meet_norm h1 h2 (hne'' u v hne)
    · rw [segment_symm ℝ (posR u) (posR v), Set.pair_comm (posR u)]
      exact meet_norm h1 h2 hne'
    · rw [segment_symm ℝ (posR u) (posR v), Set.pair_comm (posR u),
        segment_symm ℝ (posR x) (posR y), Set.pair_comm (posR x)]
      exact meet_norm h1 h2 (hne'' v u hne')

/-- **Every `G_k` is planar.** -/
theorem planar_Gk (k : ℕ) : IsPlanar (Gk k) := ⟨posR, isPlaneDrawing_Gk k⟩

end Bkkp.G5
