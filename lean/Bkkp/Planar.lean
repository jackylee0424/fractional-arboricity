import Bkkp.Statement

/-!
# Straight-line drawings from an integer certificate

`isPlanar_of_cert`: if integer points `P v` are distinct, in general position (no three collinear) and
for every two disjoint edges one edge lies strictly on one side of the line through the other,
then `v ↦ (P v : ℝ × ℝ)` is a straight-line plane drawing. Both hypotheses are finite integer
checks, decided by the kernel for the concrete witnesses.
-/

namespace Bkkp

variable {V : Type*}

/-- Twice the signed area of the triangle `a b c` (positive iff `a b c` turn left). -/
def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The same, on integer points. -/
def orientZ (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The real point of an integer point. -/
def toR (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

lemma orient_toR (a b c : ℤ × ℤ) : orient (toR a) (toR b) (toR c) = (orientZ a b c : ℝ) := by
  simp [orient, orientZ, toR]

/-- Points of a segment are collinear with its endpoints. -/
lemma orient_eq_zero_of_mem {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) : orient a b z = 0 := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  obtain rfl : s = 1 - t := by linarith
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- If `c` and `d` are strictly on the same side of the line `ab`, the segments are disjoint. -/
lemma not_mem_both_of_side {a b c d z : ℝ × ℝ}
    (h : (0 < orient a b c ∧ 0 < orient a b d) ∨ (orient a b c < 0 ∧ orient a b d < 0))
    (hz1 : z ∈ segment ℝ a b) (hz2 : z ∈ segment ℝ c d) : False := by
  have h0 := orient_eq_zero_of_mem hz1
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz2
  have key : orient a b (s • c + t • d) = s * orient a b c + t * orient a b d := by
    obtain rfl : s = 1 - t := by linarith
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [key] at h0
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : s * orient a b c = 0 := by nlinarith [mul_nonneg hs h1.le, mul_nonneg ht h2.le]
    have e2 : t * orient a b d = 0 := by nlinarith [mul_nonneg hs h1.le, mul_nonneg ht h2.le]
    rcases mul_eq_zero.1 e1 with e1 | e1 <;> rcases mul_eq_zero.1 e2 with e2 | e2 <;> linarith
  · have e1 : s * orient a b c = 0 := by
      nlinarith [mul_nonneg hs (neg_nonneg.2 h1.le), mul_nonneg ht (neg_nonneg.2 h2.le)]
    have e2 : t * orient a b d = 0 := by
      nlinarith [mul_nonneg hs (neg_nonneg.2 h1.le), mul_nonneg ht (neg_nonneg.2 h2.le)]
    rcases mul_eq_zero.1 e1 with e1 | e1 <;> rcases mul_eq_zero.1 e2 with e2 | e2 <;> linarith

/-- Two segments from a common endpoint `c` to non-collinear points meet only in `c`. -/
lemma eq_of_mem_of_mem {c a b z : ℝ × ℝ} (h : orient c a b ≠ 0)
    (hz1 : z ∈ segment ℝ c a) (hz2 : z ∈ segment ℝ c b) : z = c := by
  obtain ⟨s1, t1, -, -, h1, rfl⟩ := hz1
  obtain ⟨s2, t2, -, -, h2, e⟩ := hz2
  obtain rfl : s1 = 1 - t1 := by linarith
  obtain rfl : s2 = 1 - t2 := by linarith
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have ht : t1 * orient c a b = 0 := by
    simp only [orient]
    linear_combination (b.1 - c.1) * e2 - (b.2 - c.2) * e1
  have : t1 = 0 := by
    rcases mul_eq_zero.1 ht with h' | h'
    · exact h'
    · exact absurd h' h
  subst this
  simp

lemma side_of_Z {a b c d : ℤ × ℤ}
    (h : (0 < orientZ a b c ∧ 0 < orientZ a b d) ∨ (orientZ a b c < 0 ∧ orientZ a b d < 0)) :
    (0 < orient (toR a) (toR b) (toR c) ∧ 0 < orient (toR a) (toR b) (toR d)) ∨
    (orient (toR a) (toR b) (toR c) < 0 ∧ orient (toR a) (toR b) (toR d) < 0) := by
  simp only [orient_toR]; exact_mod_cast h

/-- The integer certificate for a straight-line plane drawing. -/
theorem isPlaneDrawing_of_cert [DecidableEq V] (G : SimpleGraph V) (P : V → ℤ × ℤ)
    (hinj : Function.Injective P)
    (hgen : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → orientZ (P a) (P b) (P c) ≠ 0)
    (hsep : ∀ u v x y, G.Adj u v → G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      (0 < orientZ (P u) (P v) (P x) ∧ 0 < orientZ (P u) (P v) (P y)) ∨
      (orientZ (P u) (P v) (P x) < 0 ∧ orientZ (P u) (P v) (P y) < 0) ∨
      (0 < orientZ (P x) (P y) (P u) ∧ 0 < orientZ (P x) (P y) (P v)) ∨
      (orientZ (P x) (P y) (P u) < 0 ∧ orientZ (P x) (P y) (P v) < 0)) :
    IsPlaneDrawing G (fun v => toR (P v)) := by
  have hgenR : ∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      orient (toR (P a)) (toR (P b)) (toR (P c)) ≠ 0 := by
    intro a b c hab hbc hac
    rw [orient_toR]
    exact_mod_cast hgen a b c hab hbc hac
  -- two edges `c a`, `c b` with a common endpoint
  have hcommon : ∀ c a b z, c ≠ a → a ≠ b → c ≠ b → z ∈ segment ℝ (toR (P c)) (toR (P a)) →
      z ∈ segment ℝ (toR (P c)) (toR (P b)) → z = toR (P c) := fun c a b z hca hab hcb h1 h2 =>
    eq_of_mem_of_mem (hgenR c a b hca hab hcb) h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    simp only [toR, Prod.mk.injEq] at hab
    exact hinj (Prod.ext (by exact_mod_cast hab.1) (by exact_mod_cast hab.2))
  · intro u v w huv hwu hwv hw
    have := orient_eq_zero_of_mem hw
    exact hgenR u v w huv.ne (Ne.symm hwv) (Ne.symm hwu) this
  · intro u v x y huv hxy hne z ⟨h1, h2⟩
    have hu := huv.ne
    have hx := hxy.ne
    by_cases hux : u = x
    · subst hux
      have hvy : v ≠ y := fun h => hne (by rw [h])
      have := hcommon u v y z hu hvy hx h1 h2
      subst this; simp
    by_cases huy : u = y
    · subst huy
      have hvx : v ≠ x := fun h => hne (by rw [h, Sym2.eq_swap])
      rw [segment_symm] at h2
      have := hcommon u v x z hu hvx (Ne.symm hx) h1 h2
      subst this; simp
    by_cases hvx : v = x
    · subst hvx
      rw [segment_symm] at h1
      have := hcommon v u y z (Ne.symm hu) (fun h => hne (by rw [h, Sym2.eq_swap])) hx h1 h2
      subst this; simp
    by_cases hvy : v = y
    · subst hvy
      rw [segment_symm] at h1 h2
      have := hcommon v u x z (Ne.symm hu) (fun h => hne (by rw [h])) (Ne.symm hx) h1 h2
      subst this; simp
    exfalso
    have hs := hsep u v x y huv hxy hux huy hvx hvy
    rcases hs with h | h | h | h
    · exact not_mem_both_of_side (side_of_Z (Or.inl h)) h1 h2
    · exact not_mem_both_of_side (side_of_Z (Or.inr h)) h1 h2
    · exact not_mem_both_of_side (side_of_Z (Or.inl h)) h2 h1
    · exact not_mem_both_of_side (side_of_Z (Or.inr h)) h2 h1

end Bkkp
