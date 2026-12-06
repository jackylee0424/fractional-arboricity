import G5Bkkp.Block
import G5Bkkp.Duality

/-!
# The family `G_k`: `k` copies of the block B11 glued at the two hubs

* `GV k = Bool ⊕ (Fin k × Fin 11)`: the hubs `inl false` (`p`, block vertex `0`) and
  `inl true` (`q`, block vertex `1`), and the inner vertex `j + 2` of copy `i` as `inr (i, j)`.
* `Gk k`: `x ~ y` iff their block vertices `loc x`, `loc y` are adjacent in `B` and `x`, `y`
  are not inner vertices of two different copies. `emb i : Fin 13 → GV k` is copy `i`
  (`adj_emb`: an induced copy of `B`).
* Weights `wG k`: `(2k - 1) k` on each hub, `wB k` on the inner vertices (`2k` on block
  vertices `2 … 5`, `2k - 1` on `6 … 12`); total `26k² - 9k` (`total_wG`).

**The forest bound** (`weight_le`, every `k ≥ 3`): every acyclic set has weight at most
`18k² - 5k`. The restriction of an acyclic `F` to copy `i` is an acyclic set `Sblk F i` of
`B` (`acyclic_blk`), so `block_bounds` applies to each copy. If both hubs are in `F`, at most one
copy joins them inside the copy (`not_two_joined`: two such copies would give two different hub
to hub paths in the forest `G[F]`). Summing: no hub `k (18k - 5)`; one hub
`(2k-1)k + k (16k - 4)`; both hubs `2(2k-1)k + (16k - 5) + (k-1)(14k - 5)`; all equal
`18k² - 5k`.

**Girth** (`five_le_egirth`, every `k`): a triangle or 4-cycle of `G_k` projects to one of `B`,
except for a 4-cycle `p x q x'` through two copies of one inner vertex, which needs a vertex of
`B` adjacent to both hubs. `B` has neither (kernel check).

**Lower bound** (`lower_Gk`): `va_f(G_k) ≥ (26k - 9) / (18k - 5)` for `k ≥ 3`, both forms.
-/

namespace Bkkp.G5

open Bkkp Bkkp.Pl Finset

/-- The vertices of `G_k`. -/
abbrev GV (k : ℕ) := Bool ⊕ (Fin k × Fin 11)

/-- The block vertex of a vertex of `G_k`. -/
def loc {k : ℕ} : GV k → Fin 13
  | .inl b => if b then 1 else 0
  | .inr (_, j) => ⟨j.val + 2, by omega⟩

/-- `false` iff `x`, `y` are inner vertices of different copies. -/
def sameB {k : ℕ} : GV k → GV k → Bool
  | .inr (i, _), .inr (i', _) => decide (i = i')
  | _, _ => true

theorem sameB_symm {k : ℕ} (x y : GV k) : sameB x y = sameB y x := by
  rcases x with b | ⟨i, j⟩ <;> rcases y with b' | ⟨i', j'⟩ <;> simp [sameB, eq_comm]

/-- **The graph `G_k`.** -/
def Gk (k : ℕ) : SimpleGraph (GV k) where
  Adj x y := B.Adj (loc x) (loc y) ∧ sameB x y = true
  symm x y h := ⟨h.1.symm, (sameB_symm y x).trans h.2⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (k : ℕ) : DecidableRel (Gk k).Adj := fun x y =>
  inferInstanceAs (Decidable (B.Adj (loc x) (loc y) ∧ sameB x y = true))

/-- Copy `i` of the block. -/
def emb {k : ℕ} (i : Fin k) (a : Fin 13) : GV k :=
  if h : a.val < 2 then .inl (decide (a.val = 1)) else .inr (i, ⟨a.val - 2, by omega⟩)

theorem loc_emb {k : ℕ} (i : Fin k) (a : Fin 13) : loc (emb i a) = a := by
  unfold emb
  split_ifs with h
  · apply Fin.ext
    by_cases h1 : a.val = 1 <;> simp [loc, h1]
    omega
  · apply Fin.ext
    simp only [loc]
    omega

theorem sameB_emb {k : ℕ} (i : Fin k) (a b : Fin 13) : sameB (emb i a) (emb i b) = true := by
  unfold emb
  split_ifs <;> simp [sameB]

theorem adj_emb {k : ℕ} (i : Fin k) (a b : Fin 13) : (Gk k).Adj (emb i a) (emb i b) ↔ B.Adj a b := by
  show B.Adj (loc _) (loc _) ∧ _ ↔ _
  rw [loc_emb, loc_emb]
  simp [sameB_emb]

theorem emb_inj {k : ℕ} (i : Fin k) : Function.Injective (emb i) := fun a b h => by
  have := congrArg loc h
  rwa [loc_emb, loc_emb] at this

theorem emb_zero {k : ℕ} (i : Fin k) : emb i 0 = .inl false := rfl

theorem emb_one {k : ℕ} (i : Fin k) : emb i 1 = .inl true := rfl

theorem copy_eq {k : ℕ} {i j : Fin k} {a b : Fin 13} (ha : 2 ≤ a.val) (h : emb i a = emb j b) :
    i = j := by
  unfold emb at h
  rw [dif_neg (by omega)] at h
  split_ifs at h
  simp_all

/-! ## Weights -/

/-- The hub weight `(2k - 1) k`. -/
def hubW (k : ℕ) : ℕ := (2 * k - 1) * k

theorem hubW_add (k : ℕ) : hubW k + k = 2 * k * k := by
  unfold hubW
  rcases k with _ | k
  · simp
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    ring

/-- The weights of `G_k`. -/
def wG (k : ℕ) : GV k → ℕ
  | .inl _ => hubW k
  | .inr (_, j) => wB k ⟨j.val + 2, by omega⟩

/-- The block vertices of copy `i` that lie in `F`. -/
def Sblk {k : ℕ} (F : Finset (GV k)) (i : Fin k) : Finset (Fin 13) :=
  univ.filter fun a => emb i a ∈ F

theorem mem_Sblk {k : ℕ} {F : Finset (GV k)} {i : Fin k} {a : Fin 13} :
    a ∈ Sblk F i ↔ emb i a ∈ F := by
  simp [Sblk]

theorem sum_blk {k : ℕ} (F : Finset (GV k)) (i : Fin k) :
    ∑ a ∈ Sblk F i, wB k a =
      ∑ j : Fin 11, if (.inr (i, j) : GV k) ∈ F then wB k ⟨j.val + 2, by omega⟩ else 0 := by
  rw [Sblk, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have e0 : wB k 0 = 0 := rfl
  have e1 : wB k (Fin.succ 0) = 0 := rfl
  simp only [e0, e1, ite_self, zero_add]
  rfl

/-- The weight of `F` split into the hubs and the copies. -/
theorem sum_split {k : ℕ} (F : Finset (GV k)) :
    ∑ x ∈ F, wG k x = (if (.inl false : GV k) ∈ F then hubW k else 0) +
      (if (.inl true : GV k) ∈ F then hubW k else 0) + ∑ i, ∑ a ∈ Sblk F i, wB k a := by
  have h1 : ∑ x ∈ F, wG k x = ∑ x, if x ∈ F then wG k x else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [sum_blk, wG]
  ring

theorem sum_wB_univ (k : ℕ) (hk : 1 ≤ k) : ∑ a : Fin 13, wB k a + 7 = 22 * k := by
  simp [Fin.sum_univ_succ, wB]
  omega

/-- **The total weight** `26k² - 9k`. -/
theorem total_wG (k : ℕ) (hk : 1 ≤ k) : ∑ x, wG k x + 9 * k = 26 * k * k := by
  have := sum_split (k := k) univ
  have hS : ∀ i : Fin k, Sblk univ i = univ := fun i => by ext; simp [Sblk]
  simp only [mem_univ, if_true, hS] at this
  rw [this, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 := sum_wB_univ k hk
  have h2 := hubW_add k
  nlinarith

/-! ## Forests restricted to a copy -/

/-- Copy `i`, restricted to `F`, as a graph homomorphism. -/
def blkHom {k : ℕ} (F : Finset (GV k)) (i : Fin k) :
    B.induce (Sblk F i : Set (Fin 13)) →g (Gk k).induce (F : Set (GV k)) where
  toFun a := ⟨emb i a.1, by have := a.2; simp only [coe_filter, Sblk] at this; simpa using this⟩
  map_rel' := fun h => (adj_emb i _ _).2 h

theorem blkHom_inj {k : ℕ} (F : Finset (GV k)) (i : Fin k) : Function.Injective (blkHom F i) :=
  fun _ _ h => Subtype.ext (emb_inj i (congrArg Subtype.val h))

theorem acyclic_blk {k : ℕ} {F : Finset (GV k)} (hF : IsAcyclicSet (Gk k) F) (i : Fin k) :
    IsAcyclicSet B (Sblk F i) :=
  hF.comap (blkHom F i) (blkHom_inj F i)

theorem exists_adj_mem_support {W : Type*} {H : SimpleGraph W} :
    ∀ {u v : W} (w : H.Walk u v), u ≠ v → ∃ x ∈ w.support, H.Adj u x
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h _, _ => ⟨_, by simp, h⟩

theorem B_not_adj_01 : ¬ B.Adj 0 1 := by decide +kernel

/-- **At most one copy joins the hubs.** -/
theorem not_two_joined {k : ℕ} {F : Finset (GV k)} (hF : IsAcyclicSet (Gk k) F) {i j : Fin k}
    (hij : i ≠ j) (h0i : (0 : Fin 13) ∈ Sblk F i) (h1i : (1 : Fin 13) ∈ Sblk F i)
    (h0j : (0 : Fin 13) ∈ Sblk F j) (h1j : (1 : Fin 13) ∈ Sblk F j)
    (ri : (B.induce (Sblk F i : Set (Fin 13))).Reachable ⟨0, h0i⟩ ⟨1, h1i⟩)
    (rj : (B.induce (Sblk F j : Set (Fin 13))).Reachable ⟨0, h0j⟩ ⟨1, h1j⟩) : False := by
  obtain ⟨wi⟩ := ri
  obtain ⟨wj⟩ := rj
  have hPi := SimpleGraph.Walk.map_isPath_of_injective (blkHom_inj F i) wi.bypass_isPath
  have hPj := SimpleGraph.Walk.map_isPath_of_injective (blkHom_inj F j) wj.bypass_isPath
  have e0 : blkHom F i ⟨0, h0i⟩ = blkHom F j ⟨0, h0j⟩ := rfl
  have e1 : blkHom F i ⟨1, h1i⟩ = blkHom F j ⟨1, h1j⟩ := rfl
  have heq := hF.path_unique ⟨(wi.bypass.map (blkHom F i)).copy e0 e1, by simpa using hPi⟩
    ⟨wj.bypass.map (blkHom F j), hPj⟩
  have hsupp := congrArg (fun p => p.1.support) heq
  simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hsupp
  have hne : (⟨0, h0i⟩ : (Sblk F i : Set (Fin 13))) ≠ ⟨1, h1i⟩ := by
    intro h; have := congrArg (fun x => x.1.val) h; simp at this
  obtain ⟨x, hx, hadj⟩ := exists_adj_mem_support wi.bypass hne
  have hx0 : x.1 ≠ 0 := fun h => hadj.ne (Subtype.ext h.symm)
  have hx1 : x.1 ≠ 1 := fun h => B_not_adj_01 (h ▸ hadj)
  have hx2 : 2 ≤ x.1.val := by
    have h0 : x.1.val ≠ 0 := fun h => hx0 (Fin.ext h)
    have h1 : x.1.val ≠ 1 := fun h => hx1 (Fin.ext h)
    omega
  have hmem : blkHom F i x ∈ (wj.bypass.support.map (blkHom F j)) := by
    rw [← hsupp]; exact List.mem_map_of_mem hx
  obtain ⟨y, -, hy⟩ := List.mem_map.1 hmem
  exact hij (copy_eq hx2 (congrArg Subtype.val hy).symm)

/-! ## The forest bound -/

theorem sum_le_card {k X c : ℕ} (f : Fin k → ℕ) (h : ∀ i, f i + c ≤ X) :
    ∑ i, f i + k * c ≤ k * X := by
  have := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at this
  exact this

/-- **Every acyclic set of `G_k` has weight at most `18k² - 5k`** (`k ≥ 3`). -/
theorem weight_le (k : ℕ) (hk : 3 ≤ k) (F : Finset (GV k)) (hF : IsAcyclicSet (Gk k) F) :
    ∑ x ∈ F, wG k x + 5 * k ≤ 18 * k * k := by
  rw [sum_split]
  have hb := fun i => block_bounds k hk (Sblk F i) (acyclic_blk hF i)
  have m0 : ∀ i, (0 : Fin 13) ∈ Sblk F i ↔ (.inl false : GV k) ∈ F := fun i => by
    rw [mem_Sblk, emb_zero]
  have m1 : ∀ i, (1 : Fin 13) ∈ Sblk F i ↔ (.inl true : GV k) ∈ F := fun i => by
    rw [mem_Sblk, emb_one]
  have hh := hubW_add k
  by_cases h0 : (.inl false : GV k) ∈ F <;> by_cases h1 : (.inl true : GV k) ∈ F
  · -- both hubs
    simp only [h0, h1, if_true]
    have h0i := fun i => (m0 i).2 h0
    have h1i := fun i => (m1 i).2 h1
    let R : Fin k → Prop := fun i =>
      (B.induce (Sblk F i : Set (Fin 13))).Reachable ⟨0, h0i i⟩ ⟨1, h1i i⟩
    classical
    let i0 : Fin k := if hex : ∃ i, R i then hex.choose else ⟨0, by omega⟩
    have key : ∀ i, (∑ a ∈ Sblk F i, wB k a) + 5 ≤ 14 * k + (if i = i0 then 2 * k else 0) := by
      intro i
      obtain ⟨-, -, -, h4⟩ := hb i
      by_cases hi : i = i0
      · rw [if_pos hi]; have := (h4 (h0i i) (h1i i)).1; omega
      · rw [if_neg hi]
        have hnr : ¬ R i := by
          intro hr
          have hex : ∃ i, R i := ⟨i, hr⟩
          have hi0 : i0 = hex.choose := by simp only [i0, dif_pos hex]
          have hr0 : R i0 := hi0 ▸ hex.choose_spec
          exact not_two_joined hF (Ne.symm (Ne.symm hi)) (h0i i) (h1i i) (h0i i0) (h1i i0) hr hr0
        have := (h4 (h0i i) (h1i i)).2 hnr
        omega
    have hs := Finset.sum_le_sum (s := univ) fun i _ => key i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' univ i0,
      if_pos (mem_univ _), Finset.sum_const, Finset.sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul] at hs
    nlinarith
  · -- only p
    simp only [h0, h1, if_true, if_false]
    have := sum_le_card (fun i => ∑ a ∈ Sblk F i, wB k a)
      (fun i => (hb i).2.1 ((m0 i).2 h0) (fun h => h1 ((m1 i).1 h)))
    nlinarith
  · -- only q
    simp only [h0, h1, if_true, if_false]
    have := sum_le_card (fun i => ∑ a ∈ Sblk F i, wB k a)
      (fun i => (hb i).2.2.1 (fun h => h0 ((m0 i).1 h)) ((m1 i).2 h1))
    nlinarith
  · -- no hub
    simp only [h0, h1, if_false]
    have := sum_le_card (fun i => ∑ a ∈ Sblk F i, wB k a)
      (fun i => (hb i).1 (fun h => h0 ((m0 i).1 h)) (fun h => h1 ((m1 i).1 h)))
    nlinarith

/-! ## The lower bound on `va_f(G_k)` -/

/-- **`va_f(G_k) ≥ (26k - 9) / (18k - 5)` for `k ≥ 3`**, for every fractional arborization in
both forms. -/
theorem lower_Gk (k : ℕ) (hk : 3 ≤ k) :
    (∀ c x, IsFracArborization (Gk k) c x → (26 * k - 9 : ℝ) / (18 * k - 5) ≤ c) ∧
    (∀ c φ, IsMeasureArborization (Gk k) c φ → (26 * k - 9 : ℝ) / (18 * k - 5) ≤ c) := by
  set y : GV k → ℝ := fun x => (wG k x : ℝ)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : ∀ x, 0 ≤ y x := fun x => by positivity
  set M : ℝ := 18 * k * k - 5 * k
  have hM0 : 0 < M := by nlinarith
  have hM : ∀ F : Finset (GV k), IsAcyclicSet (Gk k) F → ∑ x ∈ F, y x ≤ M := by
    intro F hF
    have := weight_le k hk F hF
    have : (∑ x ∈ F, wG k x : ℝ) + 5 * k ≤ 18 * k * k := by exact_mod_cast this
    simp only [y, M]; push_cast at this ⊢; linarith
  have hsum : ∑ x, y x = 26 * k * k - 9 * k := by
    have := total_wG k (by omega)
    have : (∑ x, wG k x : ℝ) + 9 * k = 26 * k * k := by exact_mod_cast this
    simp only [y]; push_cast at this ⊢; linarith
  have hden : (0 : ℝ) < 18 * k - 5 := by linarith
  have fin : ∀ c : ℝ, ∑ x, y x ≤ c * M → (26 * k - 9 : ℝ) / (18 * k - 5) ≤ c := by
    intro c hc
    rw [hsum] at hc
    rw [div_le_iff₀ hden]
    have hkpos : (0 : ℝ) < k := by linarith
    have : (k : ℝ) * (26 * k - 9) ≤ k * (c * (18 * k - 5)) := by simp only [M] at hc; nlinarith
    exact le_of_mul_le_mul_left this hkpos
  refine ⟨fun c x hx => fin c (sum_le_of_fracArborization hy hM0.le hM hx), fun c φ hφ => ?_⟩
  refine fin c (sum_le_of_measureArborization hy hM0.le hM ?_ hφ)
  rw [hsum]; nlinarith

theorem le_fracVertexArboricity_Gk (k : ℕ) (hk : 3 ≤ k) :
    (26 * k - 9 : ℝ) / (18 * k - 5) ≤ fracVertexArboricity (Gk k) :=
  Bkkp.le_fracVertexArboricity (lower_Gk k hk).1

theorem le_fracVertexArboricityBKKP_Gk (k : ℕ) (hk : 3 ≤ k) :
    (26 * k - 9 : ℝ) / (18 * k - 5) ≤ fracVertexArboricityBKKP (Gk k) :=
  Bkkp.le_fracVertexArboricityBKKP (lower_Gk k hk).2

/-! ## Girth -/

theorem B_tri : ∀ a b c : Fin 13, B.Adj a b → B.Adj b c → B.Adj c a → False := by
  decide +kernel

theorem B_sq : ∀ a b c d : Fin 13, B.Adj a b → B.Adj b c → B.Adj c d → B.Adj d a → a ≠ c →
    b ≠ d → False := by
  decide +kernel

theorem B_hubs : ∀ a : Fin 13, B.Adj 0 a → B.Adj 1 a → False := by
  decide +kernel

/-- No triangle and no 4-cycle (as vertex quadruples) gives `egirth ≥ 5`. -/
theorem five_le_egirth_of {W : Type*} (G : SimpleGraph W)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hsq : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False) :
    5 ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 := hw.three_le_length
  have hnd := hw.support_nodup
  rcases w with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3', _ | ⟨h4, w'⟩⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · exact (htri _ _ _ h1 h2 h3').elim
  · rcases w' with _ | ⟨h5, w''⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      exact (hsq _ _ _ _ h1 h2 h3' h4 (Ne.symm hnd.2.1.2) hnd.1.2.1).elim
    · simp only [SimpleGraph.Walk.length_cons]
      norm_cast
      omega

theorem same_loc {k : ℕ} {x z : GV k} (h : loc x = loc z) (hxz : x ≠ z) :
    ∃ i i' j, x = .inr (i, j) ∧ z = .inr (i', j) ∧ i ≠ i' := by
  rcases x with b | ⟨i, j⟩ <;> rcases z with b' | ⟨i', j'⟩
  · exfalso; apply hxz
    cases b <;> cases b' <;> simp_all [loc]
  · exfalso
    have := congrArg Fin.val h
    cases b <;> simp [loc] at this
  · exfalso
    have := congrArg Fin.val h
    cases b' <;> simp [loc] at this
  · have hj : j = j' := by
      have := congrArg Fin.val h
      simp only [loc] at this
      exact Fin.ext (by omega)
    subst hj
    exact ⟨i, i', j, rfl, rfl, fun h' => hxz (by rw [h'])⟩

theorem hub_between {k : ℕ} {y : GV k} {i i' : Fin k} {j j' : Fin 11}
    (h1 : (Gk k).Adj (.inr (i, j)) y) (h2 : (Gk k).Adj y (.inr (i', j'))) (hii : i ≠ i') :
    ∃ b, y = .inl b := by
  rcases y with b | ⟨i'', j''⟩
  · exact ⟨b, rfl⟩
  · exfalso
    have a := h1.2
    have c := h2.2
    simp only [sameB, decide_eq_true_eq] at a c
    exact hii (a.trans c)

theorem hubs_common {k : ℕ} {x : GV k} {b b' : Bool} (hb : b ≠ b')
    (h1 : (Gk k).Adj x (.inl b)) (h2 : (Gk k).Adj x (.inl b')) : False := by
  cases b <;> cases b'
  · exact hb rfl
  · exact B_hubs (loc x) h1.1.symm h2.1.symm
  · exact B_hubs (loc x) h2.1.symm h1.1.symm
  · exact hb rfl

/-- **`G_k` has girth at least 5** (every `k`). -/
theorem five_le_egirth (k : ℕ) : 5 ≤ (Gk k).egirth := by
  refine five_le_egirth_of _ (fun a b c h1 h2 h3 => B_tri _ _ _ h1.1 h2.1 h3.1) ?_
  intro x y z w hxy hyz hzw hwx hxz hyw
  by_cases e1 : loc x = loc z
  · obtain ⟨i, i', j, rfl, rfl, hii⟩ := same_loc e1 hxz
    obtain ⟨b, rfl⟩ := hub_between hxy hyz hii
    obtain ⟨b', rfl⟩ := hub_between hwx.symm hzw.symm hii
    exact hubs_common (fun h => hyw (by rw [h])) hxy hwx.symm
  · by_cases e2 : loc y = loc w
    · obtain ⟨i, i', j, rfl, rfl, hii⟩ := same_loc e2 hyw
      obtain ⟨b, rfl⟩ := hub_between hyz hzw hii
      obtain ⟨b', rfl⟩ := hub_between hxy.symm hwx.symm hii
      exact hubs_common (fun h => hxz (by rw [h])) hxy.symm hyz
    · exact B_sq _ _ _ _ hxy.1 hyz.1 hzw.1 hwx.1 e1 e2

end Bkkp.G5
