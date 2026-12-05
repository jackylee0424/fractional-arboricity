import SupBkkp.Family
import SupBkkp.Duality

/-!
# Every induced forest of `G(D,k)` is light

`supremum/PROOF.md`, "Proof", in the integer scaling of `Family.lean` (a vertex at depth `h`
has weight `k^(D-h)`). For a gadget of height `j` (terminals not counted) and an acyclic `S`:

* **(A)** `gw S ≤ (j+1) k^(j+1) + j k^j`;
* **(C)** if both terminals are in `S`: `gw S ≤ j k^(j+1) + (j+1) k^j`.

(These are the claims (A), (C) of PROOF.md, multiplied by the gadget mass
`(2j+1) k^(j+1)`; the error terms are those the induction actually produces, which are a little
smaller than PROOF.md's `ε_j`.)

**Key fact** (`top_unique`): if both terminals are in `S`, at most one top vertex is, since two
top vertices and the two terminals form a 4-cycle.

The induction (`gadget_bound`) restricts `S` to each block `i` of `T_{j+1}` (`blk S i`, a
vertex set of the copy of `TV k j`, still acyclic since the block is an induced copy), and adds
up the blocks; it never glues local maximisers.

Consequence (`acyclic_weight_le`): every acyclic `F ⊆ V(G(D,k))` has weight at most
`(D+1) k^D + D k^(D-1)`, while the total weight is `(2D+1) k^D` (`sum_wT`). By weak duality
(`Duality.lean`), `va_f(G(D,k)) ≥ (2D+1) k / ((D+1) k + D)`, in both the LP form and the measure
form, and this is at least `1 / ((D+1)/(2D+1) + D/k)` (the bound stated in PROOF.md).
-/

namespace Bkkp.Sup

open Finset

/-! ### A 4-cycle is not a forest (copied from `lean/Bkkp/Check.lean`) -/

theorem not_isAcyclic_of_c4 {V : Type*} {G : SimpleGraph V} {S : Set V} {a b c d : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : ¬ (G.induce S).IsAcyclic := by
  intro hG
  have e1 : (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
  have e2 : (G.induce S).Adj ⟨b, hb⟩ ⟨c, hc⟩ := hbc
  have e3 : (G.induce S).Adj ⟨c, hc⟩ ⟨d, hd⟩ := hcd
  have e4 : (G.induce S).Adj ⟨d, hd⟩ ⟨a, ha⟩ := hda
  refine hG (.cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))) ?_
  have := hab.ne; have := hbc.ne; have := hcd.ne; have := hda.ne
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_iff_eq_nil,
    SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    Sym2.eq_iff, Subtype.mk.injEq]
  refine ⟨⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> grind

/-! ### Blocks -/

/-- The part of `S` inside block `i`, as a vertex set of `TV k j`. -/
def blk {k j : ℕ} (S : Finset (TV k (j + 1))) (i : Fin k) : Finset (TV k j) :=
  univ.filter fun t => bv i t ∈ S

@[simp] lemma mem_blk {k j : ℕ} {S : Finset (TV k (j + 1))} {i : Fin k} {t : TV k j} :
    t ∈ blk S i ↔ bv i t ∈ S := by
  simp [blk]

/-- Block `i` is an induced copy of `TV k j`, so restricting an acyclic set keeps it acyclic. -/
lemma acyclic_blk {k j : ℕ} {S : Finset (TV k (j + 1))}
    (hS : IsAcyclicSet (tgraph k (j + 1)) S) (i : Fin k) :
    IsAcyclicSet (tgraph k j) (blk S i) := by
  unfold IsAcyclicSet at *
  let f : (tgraph k j).induce (blk S i : Set (TV k j)) →g
      (tgraph k (j + 1)).induce (S : Set (TV k (j + 1))) :=
    { toFun := fun t => ⟨bv i t.1, Finset.mem_coe.2 (mem_blk.1 (Finset.mem_coe.1 t.2))⟩
      map_rel' := fun {a b} h => by
        show tadj k (j + 1) (bv i a.1) (bv i b.1)
        exact (tadj_succ_inr_inr k j i i a.1 b.1).2 ⟨rfl, h⟩ }
  refine hS.comap f ?_
  intro a b h
  have h1 := congrArg Subtype.val h
  simp only [f, RelHom.coeFn_mk, Sum.inr.injEq, bv] at h1
  have h2 : ((i, a.1) : Fin k × TV k j) = (i, b.1) := h1
  exact Subtype.ext (Prod.mk.inj h2).2

/-! ### Weights of parts -/

/-- Weight of the gadget vertices in `S`. -/
def gw (k j : ℕ) (S : Finset (TV k j)) : ℕ :=
  ∑ g : Gd k j, if (Sum.inr g : TV k j) ∈ S then wG k j g else 0

/-- Weight of the terminals in `S`. -/
def tw (k j : ℕ) (S : Finset (TV k j)) : ℕ :=
  ∑ s : Bool, if (Sum.inl s : TV k j) ∈ S then k ^ (j + 1) else 0

lemma sum_wT_eq (k j : ℕ) (S : Finset (TV k j)) :
    ∑ v ∈ S, wT k j v = tw k j S + gw k j S := by
  have : ∑ v ∈ S, wT k j v = ∑ v, if v ∈ S then wT k j v else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext v; simp
  rw [this, Fintype.sum_sum_type]
  rfl

lemma tw_eq (k j : ℕ) (S : Finset (TV k j)) :
    tw k j S = (if (Sum.inl false : TV k j) ∈ S then k ^ (j + 1) else 0) +
      (if (Sum.inl true : TV k j) ∈ S then k ^ (j + 1) else 0) := by
  simp [tw, add_comm]

lemma gw_succ (k j : ℕ) (S : Finset (TV k (j + 1))) :
    gw k (j + 1) S = ∑ i : Fin k, (tw k j (blk S i) + gw k j (blk S i)) := by
  unfold gw
  rw [sum_Gd_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [wG_succ, wT, tw, mem_blk]

/-- A sum of indicator terms supported on at most one point is bounded by the largest term. -/
lemma sum_ite_le_of_unique {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) (c : ℕ) (hf : ∀ a, P a → f a ≤ c) (hP : ∀ a b, P a → P b → a = b) :
    ∑ a, (if P a then f a else 0) ≤ c := by
  by_cases h : ∃ a, P a
  · obtain ⟨a, ha⟩ := h
    rw [Finset.sum_eq_single a]
    · simpa [ha] using hf a ha
    · intro b _ hb
      have : ¬ P b := fun hPb => hb (hP b a hPb ha)
      simp [this]
    · simp
  · simp only [not_exists] at h
    simp [h]

/-! ### The key fact -/

/-- If both terminals lie in an acyclic `S`, at most one top vertex does: two top vertices and
the two terminals would form a 4-cycle. -/
lemma top_unique {k j : ℕ} {S : Finset (TV k j)} (hS : IsAcyclicSet (tgraph k j) S)
    (hp : (Sum.inl false : TV k j) ∈ S) (hq : (Sum.inl true : TV k j) ∈ S)
    {x y : Gd k j} (hx : isTop k j x) (hy : isTop k j y)
    (hxS : (Sum.inr x : TV k j) ∈ S) (hyS : (Sum.inr y : TV k j) ∈ S) : x = y := by
  by_contra hne
  refine not_isAcyclic_of_c4 (G := tgraph k j) (S := (S : Set (TV k j)))
    (a := Sum.inl false) (b := Sum.inr x) (c := Sum.inl true) (d := Sum.inr y)
    (by simpa using hp) (by simpa using hxS) (by simpa using hq) (by simpa using hyS)
    ((tadj_inl_inr k j _ x).2 hx) ((tadj_inr_inl k j _ x).2 hx)
    ((tadj_inl_inr k j _ y).2 hy) ((tadj_inr_inl k j _ y).2 hy)
    (by simp) (fun h => hne (Sum.inr_injective h)) hS

/-! ### The induction -/

/-- **Claims (A) and (C)** for a gadget of height `j`. -/
theorem gadget_bound (k : ℕ) : ∀ j (S : Finset (TV k j)), IsAcyclicSet (tgraph k j) S →
    gw k j S ≤ (j + 1) * k ^ (j + 1) + j * k ^ j ∧
    ((Sum.inl false : TV k j) ∈ S → (Sum.inl true : TV k j) ∈ S →
      gw k j S ≤ j * k ^ (j + 1) + (j + 1) * k ^ j)
  | 0, S, hS => by
    constructor
    · -- (A), base: at most all `k` singles, of weight 1 each
      unfold gw
      calc ∑ g : Gd k 0, (if (Sum.inr g : TV k 0) ∈ S then wG k 0 g else 0)
          ≤ ∑ _g : Gd k 0, 1 := Finset.sum_le_sum fun g _ => by
            split_ifs <;> simp [wG]
        _ = (0 + 1) * k ^ (0 + 1) + 0 * k ^ 0 := by
            show ∑ _g : Fin k, 1 = _
            simp
    · -- (C), base: at most one single
      intro hp hq
      unfold gw
      have := sum_ite_le_of_unique (fun g : Gd k 0 => (Sum.inr g : TV k 0) ∈ S) (wG k 0) 1
        (fun g _ => le_of_eq rfl)
        (fun a b ha hb => top_unique hS hp hq trivial trivial ha hb)
      simpa using this
  | j + 1, S, hS => by
    have IH := fun i => gadget_bound k j (blk S i) (acyclic_blk hS i)
    set x := k ^ j with hx
    have e1 : k ^ (j + 1) = k * x := by rw [hx, pow_succ, mul_comm]
    have e2 : k ^ (j + 1 + 1) = k * (k * x) := by rw [hx, pow_succ, pow_succ]; ring
    rw [gw_succ, e1, e2]
    constructor
    · -- (A): each block is at most `(j+2) k^(j+1) + (j+1) k^j`
      have hblock : ∀ i : Fin k, tw k j (blk S i) + gw k j (blk S i) ≤
          (j + 2) * (k * x) + (j + 1) * x := by
        intro i
        obtain ⟨hA, hC⟩ := IH i
        rw [e1] at hA hC
        rw [tw_eq, e1]
        by_cases hp : (Sum.inl false : TV k j) ∈ blk S i <;>
          by_cases hq : (Sum.inl true : TV k j) ∈ blk S i
        · have := hC hp hq
          simp only [hp, hq, if_true]
          nlinarith
        all_goals simp only [hp, hq, if_true, if_false]; nlinarith
      calc ∑ i : Fin k, (tw k j (blk S i) + gw k j (blk S i))
          ≤ ∑ _i : Fin k, ((j + 2) * (k * x) + (j + 1) * x) :=
            Finset.sum_le_sum fun i _ => hblock i
        _ = (j + 1 + 1) * (k * (k * x)) + (j + 1) * (k * x) := by simp; ring
    · -- (C): at most one top vertex in total; every inner part obeys (A)
      intro hp hq
      rw [Finset.sum_add_distrib]
      have htop : ∑ i : Fin k, tw k j (blk S i) ≤ k * x := by
        have h := sum_ite_le_of_unique
          (fun p : Fin k × Bool => (bv p.1 (Sum.inl p.2) : TV k (j + 1)) ∈ S)
          (fun _ => k ^ (j + 1)) (k ^ (j + 1)) (fun _ _ => le_rfl)
          (by
            intro a b ha hb
            have := top_unique hS hp hq (x := ((a.1, Sum.inl a.2) : Fin k × TV k j))
              (y := ((b.1, Sum.inl b.2) : Fin k × TV k j)) (by simp) (by simp) ha hb
            have h' : ((a.1, Sum.inl a.2) : Fin k × TV k j) = (b.1, Sum.inl b.2) := this
            simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
            exact Prod.ext h'.1 h'.2)
        rw [Fintype.sum_prod_type] at h
        simp only [tw, mem_blk]
        rw [← e1]
        exact h
      have hinner : ∑ i : Fin k, gw k j (blk S i) ≤ k * ((j + 1) * (k * x) + j * x) := by
        calc ∑ i : Fin k, gw k j (blk S i)
            ≤ ∑ _i : Fin k, ((j + 1) * (k * x) + j * x) :=
              Finset.sum_le_sum fun i _ => by have := (IH i).1; rwa [e1] at this
          _ = k * ((j + 1) * (k * x) + j * x) := by simp
      have : k * x + k * ((j + 1) * (k * x) + j * x) ≤
          (j + 1) * (k * (k * x)) + (j + 1 + 1) * (k * x) := by nlinarith
      omega

/-- **Every acyclic set of `G(D,k)` (`D = j + 1`) has weight at most
`(D+1) k^D + D k^(D-1)`.** -/
theorem acyclic_weight_le (k j : ℕ) (F : Finset (TV k j)) (hF : IsAcyclicSet (tgraph k j) F) :
    ∑ v ∈ F, wT k j v ≤ (j + 2) * k ^ (j + 1) + (j + 1) * k ^ j := by
  obtain ⟨hA, hC⟩ := gadget_bound k j F hF
  rw [sum_wT_eq, tw_eq]
  have h0 := Nat.zero_le (k ^ j)
  by_cases hp : (Sum.inl false : TV k j) ∈ F <;> by_cases hq : (Sum.inl true : TV k j) ∈ F
  · have := hC hp hq
    simp only [hp, hq, if_true]
    nlinarith
  all_goals simp only [hp, hq, if_true, if_false]; nlinarith

/-! ### The lower bound on `va_f` -/

/-- The bound in the form proved: `(2D+1) k / ((D+1) k + D)` with `D = j + 1`. -/
lemma key_ineq (k j : ℕ) (hk : 1 ≤ k) {K : ℝ}
    (h : ((2 * j + 3) * k ^ (j + 1) : ℕ) ≤ K * ((j + 2) * k ^ (j + 1) + (j + 1) * k ^ j : ℕ)) :
    ((2 * j + 3) * k : ℝ) / ((j + 2) * k + (j + 1)) ≤ K := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : (0 : ℝ) < (k : ℝ) ^ j := pow_pos hk' j
  have hden : (0 : ℝ) < (j + 2) * k + (j + 1) := by positivity
  rw [div_le_iff₀ hden]
  push_cast at h
  rw [pow_succ] at h
  have h2 : (k : ℝ) ^ j * ((2 * j + 3) * k) ≤ (k : ℝ) ^ j * (K * ((j + 2) * k + (j + 1))) := by
    nlinarith
  exact le_of_mul_le_mul_left h2 hx

/-- **The weight bound gives `va_f(G(D,k)) ≥ (2D+1) k / ((D+1) k + D)`** (LP form),
with `D = j + 1`. -/
theorem le_fracVertexArboricity_tgraph (k j : ℕ) (hk : 1 ≤ k) :
    ((2 * j + 3) * k : ℝ) / ((j + 2) * k + (j + 1)) ≤ fracVertexArboricity (tgraph k j) := by
  refine le_fracVertexArboricity fun K x hx => key_ineq k j hk ?_
  have := sum_le_of_fracArborization (y := fun v => (wT k j v : ℝ)) (fun v => by positivity)
    (M := (((j + 2) * k ^ (j + 1) + (j + 1) * k ^ j : ℕ) : ℝ)) (by positivity)
    (fun F hF => by beta_reduce; exact_mod_cast acyclic_weight_le k j F hF) hx
  beta_reduce at this
  rw [← sum_wT]; push_cast at this ⊢; exact this

/-- The same for BKKP's measure-theoretic definition of `va_f`. -/
theorem le_fracVertexArboricityBKKP_tgraph (k j : ℕ) (hk : 1 ≤ k) :
    ((2 * j + 3) * k : ℝ) / ((j + 2) * k + (j + 1)) ≤
      fracVertexArboricityBKKP (tgraph k j) := by
  refine le_fracVertexArboricityBKKP fun K φ hφ => key_ineq k j hk ?_
  have hpos : (0 : ℝ) < ∑ v, (wT k j v : ℝ) := by
    have : (0 : ℝ) < ((∑ v, wT k j v : ℕ) : ℝ) := by
      rw [sum_wT]; have : 0 < k ^ (j + 1) := pow_pos hk _; positivity
    exact_mod_cast this
  have := sum_le_of_measureArborization (y := fun v => (wT k j v : ℝ)) (fun v => by positivity)
    (M := (((j + 2) * k ^ (j + 1) + (j + 1) * k ^ j : ℕ) : ℝ)) (by positivity)
    (fun F hF => by beta_reduce; exact_mod_cast acyclic_weight_le k j F hF) hpos hφ
  beta_reduce at this
  rw [← sum_wT]; push_cast at this ⊢; exact this

/-- `(2D+1) k / ((D+1) k + D) ≥ 1 / ((D+1)/(2D+1) + D/k)`: the proved bound is at least the
one stated in PROOF.md. -/
lemma sup_bound_le (D k : ℕ) (hk : 1 ≤ k) :
    1 / (((D : ℝ) + 1) / (2 * D + 1) + D / k) ≤ ((2 * D + 1) * k : ℝ) / ((D + 1) * k + D) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hD : (0 : ℝ) ≤ D := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_add_div _ _ (by positivity) (by positivity)]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hD hk'.le, mul_nonneg (mul_nonneg hD hD) hk'.le,
    mul_nonneg (mul_nonneg hD hD) (mul_nonneg hk'.le hk'.le), mul_nonneg hD (mul_nonneg hk'.le hk'.le)]

/-- **Milestone 1 (LP form).** For all `D, k ≥ 1`:
`va_f(G(D,k)) ≥ (2D+1) k / ((D+1) k + D) ≥ 1 / ((D+1)/(2D+1) + D/k)`. -/
theorem famGraph_lower (D k : ℕ) (hD : 1 ≤ D) (hk : 1 ≤ k) :
    ((2 * D + 1) * k : ℝ) / ((D + 1) * k + D) ≤ fracVertexArboricity (famGraph D k) ∧
    1 / (((D : ℝ) + 1) / (2 * D + 1) + D / k) ≤ fracVertexArboricity (famGraph D k) := by
  obtain ⟨j, rfl⟩ : ∃ j, D = j + 1 := ⟨D - 1, by omega⟩
  have h := le_fracVertexArboricity_tgraph k j hk
  refine ⟨?_, (sup_bound_le (j + 1) k hk).trans ?_⟩ <;>
    exact Eq.trans_le (by push_cast; ring) h

/-- **Milestone 1 (measure form).** -/
theorem famGraph_lower_BKKP (D k : ℕ) (hD : 1 ≤ D) (hk : 1 ≤ k) :
    ((2 * D + 1) * k : ℝ) / ((D + 1) * k + D) ≤ fracVertexArboricityBKKP (famGraph D k) ∧
    1 / (((D : ℝ) + 1) / (2 * D + 1) + D / k) ≤ fracVertexArboricityBKKP (famGraph D k) := by
  obtain ⟨j, rfl⟩ : ∃ j, D = j + 1 := ⟨D - 1, by omega⟩
  have h := le_fracVertexArboricityBKKP_tgraph k j hk
  refine ⟨?_, (sup_bound_le (j + 1) k hk).trans ?_⟩ <;>
    exact Eq.trans_le (by push_cast; ring) h

end Bkkp.Sup
