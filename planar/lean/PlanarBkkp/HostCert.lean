import PlanarBkkp.GlueDraw

/-!
# Host drawings with lenses from integer certificates

A host is drawn at the integer points `P` (frame scale `K`: the real position of `P h` is
`P h / K`, terminals at `(∓K, 0)`). Each glued edge `(a, b)` gets a lens given by its two side
corners `Sp`, `Sm` with `Sp + Sm = P a + P b`: the affine map sending `(-1, 0), (1, 0), (0, 1),
(0, -1)` to `P a, P b, Sp, Sm` (over `K`). The lens conditions of `HostDraw` are certified by
integer functionals `f = (α, β, γ)` (value `α x + β y + γ`), searched by the kernel in a given
list:

* `L1` (host vertex `h ∉ {a, b}` outside the lens): `f ≤ 0` at the four corners, `f > 0` at `h`;
* `L2` (host edge `xy ≠ ab`): `f ≤ 0` at `a`, `b`, `f < 0` at the side corners, `f ≥ 0` at
  `x`, `y`;
* `L3` (lens `e` against lens `e'`): `f ≤ 0` at `a`, `b`, `f < 0` at the side corners of `e`,
  `f ≥ 0` at the four corners of `e'`.

`hostDraw_of_cert` turns the Boolean checks into `HostDraw`.
-/

namespace Bkkp.Pl

open Set

/-! ## Integer data and Boolean checks -/

/-- A lens: glued edge `(a, b)` and side corners `Sp`, `Sm`. -/
abbrev LensD := Nat × Nat × (Int × Int) × (Int × Int)

/-- The value of an integer functional at an integer point. -/
def evF (f : Int × Int × Int) (p : Int × Int) : Int := f.1 * p.1 + f.2.1 * p.2 + f.2.2

/-- The four corners of a lens: `a, b, Sp, Sm`. -/
def lcorners (P : List (Int × Int)) (l : LensD) : List (Int × Int) :=
  [getQ P l.1, getQ P l.2.1, l.2.2.1, l.2.2.2]

/-- `f ≤ 0` at the terminal corners and `< 0` at the side corners of `l`. -/
def negL (P : List (Int × Int)) (l : LensD) (f : Int × Int × Int) : Bool :=
  decide (evF f (getQ P l.1) ≤ 0) && decide (evF f (getQ P l.2.1) ≤ 0) &&
    decide (evF f l.2.2.1 < 0) && decide (evF f l.2.2.2 < 0)

/-- `L1` certificate for the point `q`. -/
def cOut (P : List (Int × Int)) (l : LensD) (q : Int × Int) (f : Int × Int × Int) : Bool :=
  (lcorners P l).all (fun c => decide (evF f c ≤ 0)) && decide (0 < evF f q)

/-- `L2` certificate for the segment `q1 q2`. -/
def cEdge (P : List (Int × Int)) (l : LensD) (q1 q2 : Int × Int) (f : Int × Int × Int) : Bool :=
  negL P l f && decide (0 ≤ evF f q1) && decide (0 ≤ evF f q2)

/-- `L3` certificate for the lens `l'`. -/
def cLens (P : List (Int × Int)) (l l' : LensD) (f : Int × Int × Int) : Bool :=
  negL P l f && (lcorners P l').all (fun c => decide (0 ≤ evF f c))

/-- `σ₁ x + σ₂ y ≤ K` for all four sign choices. -/
def inCl (K : Int) (p : Int × Int) : Bool :=
  decide (p.1 + p.2 ≤ K) && decide (p.1 - p.2 ≤ K) && decide (-p.1 + p.2 ≤ K) &&
    decide (-p.1 - p.2 ≤ K)

/-- `σ₁ x + σ₂ y < K` for all four sign choices. -/
def inOpen (K : Int) (p : Int × Int) : Bool :=
  decide (p.1 + p.2 < K) && decide (p.1 - p.2 < K) && decide (-p.1 + p.2 < K) &&
    decide (-p.1 - p.2 < K)

/-- The checks on one lens: corners in the closed frame, centre in the open frame, a genuine
quadrilateral, consistent side corners, and the `L1`, `L2` certificates. -/
def lensOk (n : Nat) (K : Int) (P : List (Int × Int)) (E : List (Nat × Nat))
    (fs : List (Int × Int × Int)) (l : LensD) : Bool :=
  (lcorners P l).all (inCl K) &&
  inOpen (2 * K) (getQ P l.1 + getQ P l.2.1) &&
  !(orientI (getQ P l.1) (getQ P l.2.1) l.2.2.1 == 0) &&
  (l.2.2.1 + l.2.2.2 == getQ P l.1 + getQ P l.2.1) &&
  Nat.blt l.1 n && Nat.blt l.2.1 n && adjN E l.1 l.2.1 &&
  allLt (fun h => Nat.beq h l.1 || Nat.beq h l.2.1 || fs.any (cOut P l (getQ P h))) n &&
  E.all (fun e => sameE e.1 e.2 l.1 l.2.1 || fs.any (cEdge P l (getQ P e.1) (getQ P e.2)))

/-- The default lens (never used for valid indices). -/
def dfl : LensD := (0, 0, (0, 0), (0, 0))

/-- All host checks. -/
def hostOk (n : Nat) (K : Nat) (P : List (Int × Int)) (E : List (Nat × Nat))
    (LS : List LensD) (fs : List (Int × Int × Int)) : Bool :=
  injB P n && genB P n E && sepB P E E &&
  (getQ P 0 == ((-(K : Int)), 0)) && (getQ P 1 == ((K : Int), 0)) &&
  allLt (fun i => Nat.blt i 2 || inOpen K (getQ P i)) n &&
  adjN E 0 1 &&
  LS.all (lensOk n K P E fs) &&
  allLt (fun i => allLt (fun j => Nat.beq i j ||
    fs.any (cLens P (LS.getD i dfl) (LS.getD j dfl))) LS.length) LS.length

/-! ## The real objects -/

/-- The real point of an integer point at frame scale `K`. -/
noncomputable def rp (K : Nat) (p : Int × Int) : ℝ × ℝ := ((p.1 : ℝ) / K, (p.2 : ℝ) / K)

/-- The lens map of an integer lens. -/
noncomputable def lensOf (K : Nat) (P : List (Int × Int)) (l : LensD) : Lens where
  c := (((getQ P l.1).1 + (getQ P l.2.1).1 : ℝ) / (2 * K),
        ((getQ P l.1).2 + (getQ P l.2.1).2 : ℝ) / (2 * K))
  u := (((getQ P l.2.1).1 - (getQ P l.1).1 : ℝ) / (2 * K),
        ((getQ P l.2.1).2 - (getQ P l.1).2 : ℝ) / (2 * K))
  v := ((l.2.2.1.1 - l.2.2.2.1 : ℝ) / (2 * K), (l.2.2.1.2 - l.2.2.2.2 : ℝ) / (2 * K))

/-- The real functional of an integer functional. -/
noncomputable def linF (K : Nat) (f : Int × Int × Int) : ℝ × ℝ → ℝ :=
  lin (f.1 : ℝ) (f.2.1 : ℝ) ((f.2.2 : ℝ) / K)

section real

variable {K : Nat} (hK : 0 < K)
include hK

lemma linF_rp (f : Int × Int × Int) (p : Int × Int) :
    linF K f (rp K p) = (evF f p : ℝ) / K := by
  have : (K : ℝ) ≠ 0 := by positivity
  simp only [linF, lin, rp, evF]; push_cast; field_simp

lemma linF_rp_nonpos {f : Int × Int × Int} {p : Int × Int} (h : evF f p ≤ 0) :
    linF K f (rp K p) ≤ 0 := by
  rw [linF_rp hK]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)

lemma linF_rp_neg {f : Int × Int × Int} {p : Int × Int} (h : evF f p < 0) :
    linF K f (rp K p) < 0 := by
  rw [linF_rp hK]; exact div_neg_of_neg_of_pos (by exact_mod_cast h) (by positivity)

lemma linF_rp_nonneg {f : Int × Int × Int} {p : Int × Int} (h : 0 ≤ evF f p) :
    0 ≤ linF K f (rp K p) := by
  rw [linF_rp hK]; exact div_nonneg (by exact_mod_cast h) (by positivity)

lemma linF_rp_pos {f : Int × Int × Int} {p : Int × Int} (h : 0 < evF f p) :
    0 < linF K f (rp K p) := by
  rw [linF_rp hK]; exact div_pos (by exact_mod_cast h) (by positivity)

/-- The corners of `lensOf`. -/
lemma lensOf_corners (P : List (Int × Int)) (l : LensD)
    (hs : l.2.2.1 + l.2.2.2 = getQ P l.1 + getQ P l.2.1) :
    (lensOf K P l).map (-1, 0) = rp K (getQ P l.1) ∧ (lensOf K P l).map (1, 0) = rp K (getQ P l.2.1) ∧
    (lensOf K P l).map (0, 1) = rp K l.2.2.1 ∧ (lensOf K P l).map (0, -1) = rp K l.2.2.2 := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have e1 := congrArg (fun p : Int × Int => ((p.1 : ℤ) : ℝ)) hs
  have e2 := congrArg (fun p : Int × Int => ((p.2 : ℤ) : ℝ)) hs
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at e1 e2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;>
    simp only [Lens.map, lensOf, rp] <;> field_simp <;> linarith

lemma lensOf_term (P : List (Int × Int)) (l : LensD)
    (hs : l.2.2.1 + l.2.2.2 = getQ P l.1 + getQ P l.2.1) (t : Bool) :
    (lensOf K P l).map (term t) = rp K (getQ P (if t then l.2.1 else l.1)) := by
  obtain ⟨c1, c2, -, -⟩ := lensOf_corners hK P l hs
  cases t
  · simpa [term, sgn] using c1
  · simpa [term, sgn] using c2

end real

/-! ## Soundness of the checks -/

theorem inOpen_sound {K : Int} {p : Int × Int} (h : inOpen K p = true) :
    p.1 + p.2 < K ∧ p.1 - p.2 < K ∧ -p.1 + p.2 < K ∧ -p.1 - p.2 < K := by
  simp only [inOpen, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  exact ⟨a, b, c, d⟩

theorem inCl_sound {K : Int} {p : Int × Int} (h : inCl K p = true) :
    p.1 + p.2 ≤ K ∧ p.1 - p.2 ≤ K ∧ -p.1 + p.2 ≤ K ∧ -p.1 - p.2 ≤ K := by
  simp only [inCl, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  exact ⟨a, b, c, d⟩

lemma rp_mem_U {K : Nat} (hK : 0 < K) {p : Int × Int} (h : inOpen K p = true) : rp K p ∈ U := by
  obtain ⟨h1, h2, h3, h4⟩ := inOpen_sound h
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  simp only [U, rp, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← sub_neg] <;>
  · field_simp
    have := (show ((p.1 : ℝ) + p.2 < K) by exact_mod_cast h1)
    have := (show ((p.1 : ℝ) - p.2 < K) by exact_mod_cast h2)
    have := (show (-(p.1 : ℝ) + p.2 < K) by exact_mod_cast h3)
    have := (show (-(p.1 : ℝ) - p.2 < K) by exact_mod_cast h4)
    linarith

/-- A plane drawing stays plane under an injective affine map. -/
lemma isPlaneDrawing_lens {V : Type*} {G : SimpleGraph V} {p : V → ℝ × ℝ} (hp : IsPlaneDrawing G p)
    {L : Lens} (hL : L.det ≠ 0) : IsPlaneDrawing G (fun v => L.map (p v)) := by
  have hi := L.map_injective hL
  refine ⟨hi.comp hp.1, fun u v w huv hwu hwv hw => ?_, fun u v x y huv hxy hne z hz => ?_⟩
  · obtain ⟨z0, hz0, he⟩ := L.seg_preimage hw
    rw [hi he] at hz0
    exact hp.2.1 u v w huv hwu hwv hz0
  · obtain ⟨h1, h2⟩ := hz
    obtain ⟨z0, hz0, rfl⟩ := L.seg_preimage h1
    obtain ⟨z1, hz1, he⟩ := L.seg_preimage h2
    rw [hi he] at hz1
    have := hp.2.2 u v x y huv hxy hne ⟨hz0, hz1⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
    exact ⟨this.1.imp (congrArg _) (congrArg _), this.2.imp (congrArg _) (congrArg _)⟩

/-- The scaling lens `w ↦ w / K`. -/
noncomputable def scaleLens (K : Nat) : Lens := ⟨(0, 0), (1 / K, 0), (0, 1 / K)⟩

lemma scaleLens_map (K : Nat) (p : Int × Int) : (scaleLens K).map (toR p) = rp K p := by
  simp [scaleLens, Lens.map, toR, rp, div_eq_mul_inv, mul_comm]

lemma lcorners_mem (P : List (Int × Int)) (l : LensD) :
    getQ P l.1 ∈ lcorners P l ∧ getQ P l.2.1 ∈ lcorners P l ∧ l.2.2.1 ∈ lcorners P l ∧
      l.2.2.2 ∈ lcorners P l := by
  simp [lcorners]

/-- The specific drawing of `isPlanar_of_checks` (same proof, keeping the drawing). -/
theorem isPlaneDrawing_of_checks {n : Nat} (G : SimpleGraph (Fin n)) (E : List (Nat × Nat))
    (Q : List (Int × Int))
    (hE : ∀ u v, G.Adj u v → (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)
    (hinj : injB Q n = true) (hgen : genB Q n E = true) (hsep : sepB Q E E = true) :
    IsPlaneDrawing G (fun v => toR (getQ Q v.val)) := by
  have hgen' := genB_sound Q n E hgen
  have hsep' := sepB_sound Q E E hsep
  refine isPlaneDrawing_of_cert G (fun v => getQ Q v.val) ?_ ?_ ?_
  · intro a b hab
    simp only at hab
    by_contra hne
    have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have := (allLt_iff _ _).1 ((allLt_iff _ n).1 hinj b.val b.2) a.val hlt
      simp [hab] at this
    · have := (allLt_iff _ _).1 ((allLt_iff _ n).1 hinj a.val a.2) b.val hlt
      simp [hab] at this
  · intro u v w huv hwu hwv
    have hwu' : w.val ≠ u.val := fun h => hwu (Fin.ext h)
    have hwv' : w.val ≠ v.val := fun h => hwv (Fin.ext h)
    rcases hE u v huv with h | h
    · exact hgen' _ h w.val w.2 hwu' hwv'
    · have := hgen' _ h w.val w.2 hwv' hwu'
      simp only at this
      rw [orientZ_swap]; simpa using this
  · intro u v x y huv hxy hux huy hvx hvy
    have hux' : u.val ≠ x.val := fun h => hux (Fin.ext h)
    have huy' : u.val ≠ y.val := fun h => huy (Fin.ext h)
    have hvx' : v.val ≠ x.val := fun h => hvx (Fin.ext h)
    have hvy' : v.val ≠ y.val := fun h => hvy (Fin.ext h)
    rcases hE u v huv with h1 | h1 <;> rcases hE x y hxy with h2 | h2
    · exact hsep' _ h1 _ h2 hux' huy' hvx' hvy'
    · exact (hsep' _ h1 _ h2 huy' hux' hvy' hvx').swap2
    · exact (hsep' _ h1 _ h2 hvx' hvy' hux' huy').swap1
    · exact (hsep' _ h1 _ h2 hvy' hvx' huy' hux').swap1.swap2

/-- The negated functional. -/
def negF (f : Int × Int × Int) : Int × Int × Int := (-f.1, -f.2.1, -f.2.2)

lemma evF_negF (f : Int × Int × Int) (p : Int × Int) : evF (negF f) p = - evF f p := by
  simp [evF, negF]; ring

lemma linF_negF (K : Nat) (f : Int × Int × Int) (z : ℝ × ℝ) : linF K (negF f) z = - linF K f z := by
  simp [linF, negF, lin]; ring

/-- The four diamond functionals: `σ₁ x + σ₂ y - K`. -/
def dfun (s1 s2 : Int) (K : Nat) : Int × Int × Int := (s1, s2, -(K : Int))

section lensfacts

variable {K : Nat} (hK : 0 < K) (P : List (Int × Int)) (l : LensD)
  (hs : l.2.2.1 + l.2.2.2 = getQ P l.1 + getQ P l.2.1)
include hK hs

/-- A functional `≤ 0` at the four integer corners is `≤ 0` on the lens. -/
lemma lensOf_le {f : Int × Int × Int} (hf : ∀ c ∈ lcorners P l, evF f c ≤ 0) {w : ℝ × ℝ}
    (hw : w ∈ Ucl) : linF K f ((lensOf K P l).map w) ≤ 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := lensOf_corners hK P l hs
  obtain ⟨m1, m2, m3, m4⟩ := lcorners_mem P l
  exact lens_le (by rw [c2]; exact linF_rp_nonpos hK (hf _ m2))
    (by rw [c1]; exact linF_rp_nonpos hK (hf _ m1)) (by rw [c3]; exact linF_rp_nonpos hK (hf _ m3))
    (by rw [c4]; exact linF_rp_nonpos hK (hf _ m4)) hw

/-- `negL` certificate: where the functional is `≥ 0`, the point is a terminal corner. -/
lemma lensOf_eq {f : Int × Int × Int} (hf : negL P l f = true) {w : ℝ × ℝ} (hw : w ∈ Ucl)
    (hg : 0 ≤ linF K f ((lensOf K P l).map w)) : ∃ t, w = term t := by
  simp only [negL, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
  obtain ⟨c1, c2, c3, c4⟩ := lensOf_corners hK P l hs
  exact lens_eq (by rw [c2]; exact linF_rp_nonpos hK h2) (by rw [c1]; exact linF_rp_nonpos hK h1)
    (by rw [c3]; exact linF_rp_neg hK h3) (by rw [c4]; exact linF_rp_neg hK h4) hw hg

end lensfacts

/-- The parts of `lensOk`. -/
lemma lensOk_parts {n : Nat} {K : Int} {P : List (Int × Int)} {E : List (Nat × Nat)}
    {fs : List (Int × Int × Int)} {l : LensD} (h : lensOk n K P E fs l = true) :
    (∀ c ∈ lcorners P l, inCl K c = true) ∧ inOpen (2 * K) (getQ P l.1 + getQ P l.2.1) = true ∧
    orientI (getQ P l.1) (getQ P l.2.1) l.2.2.1 ≠ 0 ∧
    l.2.2.1 + l.2.2.2 = getQ P l.1 + getQ P l.2.1 ∧
    l.1 < n ∧ l.2.1 < n ∧ adjN E l.1 l.2.1 = true ∧
    (∀ h < n, h = l.1 ∨ h = l.2.1 ∨ ∃ f ∈ fs, cOut P l (getQ P h) f = true) ∧
    (∀ e ∈ E, sameE e.1 e.2 l.1 l.2.1 = true ∨
      ∃ f ∈ fs, cEdge P l (getQ P e.1) (getQ P e.2) f = true) := by
  simp only [lensOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩, hh⟩, hi⟩ := h
  refine ⟨List.all_eq_true.1 ha, hb, ?_, by simpa using hd, by simpa using he, by simpa using hf,
    hg, ?_, ?_⟩
  · intro h0; simp [h0] at hc
  · intro h hh'
    have := (allLt_iff _ n).1 hh h hh'
    simp only [Bool.or_eq_true, List.any_eq_true] at this
    rcases this with (h1 | h1) | h1
    · exact Or.inl (Nat.eq_of_beq_eq_true h1)
    · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h1))
    · exact Or.inr (Or.inr h1)
  · intro e he'
    have := List.all_eq_true.1 hi e he'
    simpa only [Bool.or_eq_true, List.any_eq_true] using this

lemma sameE_sound {a b x y : Nat} (h : sameE a b x y = true) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  simp only [sameE, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
  · exact Or.inr ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩

lemma det_formula {K : ℝ} (hK : K ≠ 0) (a1 a2 b1 b2 s1 s2 t1 t2 : ℝ) (h1 : s1 + t1 = a1 + b1)
    (h2 : s2 + t2 = a2 + b2) :
    (b1 - a1) / (2 * K) * ((s2 - t2) / (2 * K)) - (b2 - a2) / (2 * K) * ((s1 - t1) / (2 * K)) =
      ((b1 - a1) * (s2 - a2) - (b2 - a2) * (s1 - a1)) / (2 * K ^ 2) := by
  obtain rfl : t1 = a1 + b1 - s1 := by linarith
  obtain rfl : t2 = a2 + b2 - s2 := by linarith
  field_simp
  ring

lemma lensOf_det {K : Nat} (hK : 0 < K) (P : List (Int × Int)) (l : LensD)
    (hs : l.2.2.1 + l.2.2.2 = getQ P l.1 + getQ P l.2.1) :
    (lensOf K P l).det = (orientI (getQ P l.1) (getQ P l.2.1) l.2.2.1 : ℝ) / (2 * (K : ℝ) ^ 2) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have e1 := congrArg (fun p : Int × Int => ((p.1 : ℤ) : ℝ)) hs
  have e2 := congrArg (fun p : Int × Int => ((p.2 : ℤ) : ℝ)) hs
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at e1 e2
  simp only [Lens.det, lensOf]
  rw [det_formula hK' _ _ _ _ _ _ _ _ e1 e2]
  push_cast [orientI]
  ring

lemma lensOf_U {K : Nat} (hK : 0 < K) (P : List (Int × Int)) (l : LensD)
    (hs : l.2.2.1 + l.2.2.2 = getQ P l.1 + getQ P l.2.1)
    (hcl : ∀ c ∈ lcorners P l, inCl K c = true)
    (hop : inOpen (2 * K) (getQ P l.1 + getQ P l.2.1) = true) {w : ℝ × ℝ} (hw : w ∈ U) :
    (lensOf K P l).map w ∈ U := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have key : ∀ σ1 σ2 : ℝ, (∀ c ∈ lcorners P l, σ1 * c.1 + σ2 * c.2 ≤ K) →
      σ1 * ((getQ P l.1).1 + (getQ P l.2.1).1) + σ2 * ((getQ P l.1).2 + (getQ P l.2.1).2) <
        2 * K →
      lin σ1 σ2 (-1) ((lensOf K P l).map w) < 0 := by
    intro σ1 σ2 hc h0
    obtain ⟨c1, c2, c3, c4⟩ := lensOf_corners hK P l hs
    obtain ⟨m1, m2, m3, m4⟩ := lcorners_mem P l
    have hr : ∀ c ∈ lcorners P l, lin σ1 σ2 (-1) (rp K c) ≤ 0 := by
      intro c hc'
      have h := hc c hc'
      have : lin σ1 σ2 (-1) (rp K c) = (σ1 * c.1 + σ2 * c.2 - K) / K := by
        simp only [lin, rp]; field_simp; ring
      rw [this]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hK'.le
    have hc0 : lin σ1 σ2 (-1) (lensOf K P l).c < 0 := by
      have : lin σ1 σ2 (-1) (lensOf K P l).c = (σ1 * ((getQ P l.1).1 + (getQ P l.2.1).1) +
          σ2 * ((getQ P l.1).2 + (getQ P l.2.1).2) - 2 * K) / (2 * K) := by
        simp only [lin, lensOf]; field_simp; ring
      rw [this]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    exact lens_lt (by rw [c2]; exact hr _ m2) (by rw [c1]; exact hr _ m1)
      (by rw [c3]; exact hr _ m3) (by rw [c4]; exact hr _ m4) hc0 hw
  have hcR : ∀ c ∈ lcorners P l, (c.1 : ℝ) + c.2 ≤ K ∧ (c.1 : ℝ) - c.2 ≤ K ∧
      -(c.1 : ℝ) + c.2 ≤ K ∧ -(c.1 : ℝ) - c.2 ≤ K := by
    intro c hc'
    obtain ⟨h1, h2, h3, h4⟩ := inCl_sound (hcl c hc')
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  obtain ⟨o1, o2, o3, o4⟩ := inOpen_sound hop
  simp only [Prod.fst_add, Prod.snd_add] at o1 o2 o3 o4
  have o1' : ((getQ P l.1).1 + (getQ P l.2.1).1 : ℝ) + ((getQ P l.1).2 + (getQ P l.2.1).2) <
      2 * K := by exact_mod_cast o1
  have o2' : ((getQ P l.1).1 + (getQ P l.2.1).1 : ℝ) - ((getQ P l.1).2 + (getQ P l.2.1).2) <
      2 * K := by exact_mod_cast o2
  have o3' : -((getQ P l.1).1 + (getQ P l.2.1).1 : ℝ) + ((getQ P l.1).2 + (getQ P l.2.1).2) <
      2 * K := by exact_mod_cast o3
  have o4' : -((getQ P l.1).1 + (getQ P l.2.1).1 : ℝ) - ((getQ P l.1).2 + (getQ P l.2.1).2) <
      2 * K := by exact_mod_cast o4
  have k1 := key 1 1 (fun c hc => by have := (hcR c hc).1; linarith) (by linarith)
  have k2 := key 1 (-1) (fun c hc => by have := (hcR c hc).2.1; linarith) (by linarith)
  have k3 := key (-1) 1 (fun c hc => by have := (hcR c hc).2.2.1; linarith) (by linarith)
  have k4 := key (-1) (-1) (fun c hc => by have := (hcR c hc).2.2.2; linarith) (by linarith)
  simp only [lin] at k1 k2 k3 k4
  simp only [U, Set.mem_setOf_eq]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The host checks give `HostDraw`.** -/
theorem hostDraw_of_cert {m r : Nat} (E : List (Nat × Nat)) (K : Nat) (hK : 0 < K)
    (P : List (Int × Int)) (LS : List LensD) (fs : List (Int × Int × Int))
    (he : Fin r → Fin (m + 2) × Fin (m + 2)) (hlen : LS.length = r)
    (hhe : ∀ e : Fin r, (he e).1.val = (LS.getD e.val dfl).1 ∧
      (he e).2.val = (LS.getD e.val dfl).2.1)
    (hok : hostOk (m + 2) K P E LS fs = true) :
    HostDraw (gOf (m + 2) E) he (fun h => rp K (getQ P h.val))
      (fun e => lensOf K P (LS.getD e.val dfl)) := by
  simp only [hostOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hinj, hgen⟩, hsep⟩, hP0⟩, hP1⟩, hin⟩, h01⟩, hlens⟩, hL3⟩ := hok
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hP0' : getQ P 0 = (-(K : Int), 0) := by simpa using hP0
  have hP1' : getQ P 1 = ((K : Int), 0) := by simpa using hP1
  -- the lenses
  have hLmem : ∀ e : Fin r, LS.getD e.val dfl ∈ LS := fun e => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hl : ∀ e : Fin r, lensOk (m + 2) K P E fs (LS.getD e.val dfl) = true :=
    fun e => (List.all_eq_true.1 hlens) _ (hLmem e)
  have hsum : ∀ e : Fin r, (LS.getD e.val dfl).2.2.1 + (LS.getD e.val dfl).2.2.2 =
      getQ P (LS.getD e.val dfl).1 + getQ P (LS.getD e.val dfl).2.1 :=
    fun e => (lensOk_parts (hl e)).2.2.2.1
  have hab : ∀ e : Fin r, (he e).1 ≠ (he e).2 := by
    intro e h
    obtain ⟨-, -, hc, -⟩ := lensOk_parts (hl e)
    obtain ⟨e1, e2⟩ := hhe e
    have h' : (LS.getD e.val dfl).1 = (LS.getD e.val dfl).2.1 := by rw [← e1, ← e2, h]
    rw [h'] at hc
    apply hc
    simp [orientI]
  -- corner positions
  have hcorner : ∀ e t, (lensOf K P (LS.getD e.val dfl)).map (term t) =
      rp K (getQ P (hend he e t).val) := by
    intro e t
    rw [lensOf_term hK P _ (hsum e)]
    obtain ⟨h1, h2⟩ := hhe e
    cases t <;> simp [hend, h1, h2]
  refine ⟨?_, ?_, ?_, fun i => ?_, ?_, fun e => ?_, hcorner, fun e => ?_, fun e w hw => ?_,
    fun e h w hw hwh => ?_, fun e h1 h2 hadj hne w hw hz => ?_, fun e f hef w hw w' hw' hww => ?_⟩
  · -- plane
    have h0 := isPlaneDrawing_of_checks (gOf (m + 2) E) E P (fun _ _ h => h.2) hinj hgen hsep
    have hdet : (scaleLens K).det ≠ 0 := by
      simp only [scaleLens, Lens.det, mul_zero, sub_zero]; positivity
    have := isPlaneDrawing_lens h0 hdet
    simpa only [scaleLens_map] using this
  · simp [rp, hP0', term, sgn, hK'.ne']
  · simp [rp, Fin.val_one, hP1', term, sgn, hK'.ne']
  · have := (allLt_iff _ _).1 hin (i.val + 2) (by omega)
    simp only [Bool.or_eq_true, Nat.blt_eq] at this
    exact rp_mem_U hK (this.resolve_left (by omega))
  · rw [gOf_adj]; exact ⟨by simp, h01⟩
  · rw [gOf_adj]
    obtain ⟨e1, e2⟩ := hhe e
    obtain ⟨-, -, -, -, -, -, hadj, -⟩ := lensOk_parts (hl e)
    refine ⟨fun h => hab e (Fin.ext h), ?_⟩
    rw [e1, e2]; exact hadj
  · -- the determinant
    obtain ⟨-, -, hc, hs, -⟩ := lensOk_parts (hl e)
    rw [lensOf_det hK P _ hs]
    exact div_ne_zero (by exact_mod_cast hc) (by positivity)
  · -- lenses map `U` into `U`
    obtain ⟨hcl, hop, -, hs, -⟩ := lensOk_parts (hl e)
    exact lensOf_U hK P _ hs hcl hop hw
  · -- `L1`
    obtain ⟨-, -, -, hs, -, -, -, hout, -⟩ := lensOk_parts (hl e)
    rcases hout h.val h.2 with h1 | h1 | ⟨f, -, hf⟩
    · exact ⟨false, Fin.ext (by simp [hend, (hhe e).1, h1])⟩
    · exact ⟨true, Fin.ext (by simp [hend, (hhe e).2, h1])⟩
    · simp only [cOut, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
      have h1 := lensOf_le hK P _ hs hf.1 hw
      rw [show (lensOf K P (LS.getD e.val dfl)).map w = rp K (getQ P h.val) from hwh] at h1
      exact absurd h1 (not_le.2 (linF_rp_pos hK hf.2))
  · -- `L2`
    obtain ⟨-, -, -, hs, -, -, -, -, hedge⟩ := lensOk_parts (hl e)
    rw [gOf_adj, adjN_iff] at hadj
    obtain ⟨-, hE⟩ := hadj
    have key : ∀ x y : Fin (m + 2), (x.val, y.val) ∈ E → s(x, y) = s(h1, h2) →
        ∃ t, w = term t := by
      intro x y hxy hs'
      rcases hedge _ hxy with hsame | ⟨f, -, hf⟩
      · exfalso
        apply hne
        rw [← hs']
        rcases sameE_sound hsame with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · have ex : x = (he e).1 := Fin.ext (by rw [(hhe e).1]; exact a1)
          have ey : y = (he e).2 := Fin.ext (by rw [(hhe e).2]; exact a2)
          rw [ex, ey]
        · have ex : x = (he e).2 := Fin.ext (by rw [(hhe e).2]; exact a1)
          have ey : y = (he e).1 := Fin.ext (by rw [(hhe e).1]; exact a2)
          rw [ex, ey, Sym2.eq_swap]
      · simp only [cEdge, Bool.and_eq_true, decide_eq_true_eq] at hf
        obtain ⟨⟨hn, hx⟩, hy⟩ := hf
        have px := linF_rp_nonneg hK hx
        have py := linF_rp_nonneg hK hy
        rw [Sym2.eq_iff] at hs'
        have hg : 0 ≤ linF K f ((lensOf K P (LS.getD e.val dfl)).map w) := by
          rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact lin_seg_nonneg px py hz
          · exact lin_seg_nonneg py px hz
        exact lensOf_eq hK P _ hs hn hw hg
    rcases hE with h | h
    · exact key h1 h2 h rfl
    · exact key h2 h1 h Sym2.eq_swap
  · -- `L3`
    have hi := (allLt_iff _ _).1 ((allLt_iff _ _).1 hL3 e.val (by omega)) f.val (by omega)
    simp only [Bool.or_eq_true, List.any_eq_true] at hi
    rcases hi with h | ⟨g, -, hg⟩
    · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) hef
    · simp only [cLens, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
      obtain ⟨hn, hc⟩ := hg
      obtain ⟨-, -, -, hs, -⟩ := lensOk_parts (hl e)
      obtain ⟨-, -, -, hs', -⟩ := lensOk_parts (hl f)
      have h1 := lensOf_le hK P _ hs' (f := negF g)
        (fun c hc' => by rw [evF_negF]; linarith [hc c hc']) hw'
      rw [linF_negF, ← hww] at h1
      exact lensOf_eq hK P _ hs hn hw (by linarith)

end Bkkp.Pl
