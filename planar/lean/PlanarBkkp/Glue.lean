import PlanarBkkp.CheckSound

/-!
# Gluing gadgets on edges: the vertex types, the graph, and the profile calculus

`planar/PROOF.md` §1. A *gadget* is a graph on `Bool ⊕ C`: the two terminals
`inl false` (`u`) and `inl true` (`v`) and the inner vertices `C`.

**Gluing** (`glue`). A host graph `H` on `Fin (m + 2)` (terminals `0`, `1`, inner vertices
`2, …, m + 1`) and `r` host edges `he e = (a_e, b_e)`. The composite gadget has inner vertices
`GlueV m r C = Fin m ⊕ (Fin r × C)`: the host's inner vertices, and one copy of `C` per glued
edge. Copy `e` of the child gadget is attached by `cemb e`, which sends the child's terminals to
the host vertices `a_e`, `b_e`. The composite's edges are the images of the host's edges and of
the children's edges.

**Profiles** (`ProfA G w P`): for every acyclic set `S`, the weight of the inner vertices in `S`
is at most `P (u ∈ S) (v ∈ S)`.

**The gluing calculus** (`glue_prof`): if the child satisfies `P`, and every acyclic set `T` of
the host has `w_host(T) + Σ_e P (a_e ∈ T) (b_e ∈ T) ≤ P' (0 ∈ T) (1 ∈ T)`, then the composite
satisfies `P'`. Only the trivial direction of the gluing lemma of planar/PROOF.md §1 is
needed: the restriction of a forest of the composite to the host, or to a copy of the child, is
a forest (`acyclic_comap`).

`glue_prof_off` is the form used for concrete hosts: profiles `s + offs[idx]`, and the host
inequality checked by the kernel enumeration of `Check.lean` (`host_of_check`).
-/

namespace Bkkp.Pl

open Finset

/-! ## Restricting acyclic sets along injective homomorphisms -/

theorem acyclic_comap {V W : Type*} [Fintype V] [DecidableEq W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : V → W) (hf : Function.Injective f)
    (hom : ∀ a b, G.Adj a b → G'.Adj (f a) (f b)) {S : Finset W} (hS : IsAcyclicSet G' S) :
    IsAcyclicSet G (univ.filter fun a => f a ∈ S) := by
  classical
  unfold IsAcyclicSet at *
  let g : G.induce ((univ.filter fun a => f a ∈ S : Finset V) : Set V) →g
      G'.induce (S : Set W) :=
    { toFun := fun t => ⟨f t.1, by have := t.2; simp only [coe_filter, mem_univ, true_and,
        Set.mem_setOf_eq] at this; exact this⟩
      map_rel' := fun {a b} h => hom a.1 b.1 h }
  refine hS.comap g ?_
  intro a b h
  exact Subtype.ext (hf (congrArg Subtype.val h))

/-! ## The composite vertex type and graph -/

/-- Inner vertices of a composite gadget: host inner vertices and one copy of the child's inner
vertices per glued edge. -/
abbrev GlueV (m r : ℕ) (C : Type) : Type := Fin m ⊕ (Fin r × C)

/-- Host vertex `a` as a vertex of the composite: `0 ↦ u`, `1 ↦ v`, `i + 2 ↦` inner `i`. -/
def hemb (m r : ℕ) (C : Type) (a : Fin (m + 2)) : Bool ⊕ GlueV m r C :=
  if h0 : a.val = 0 then .inl false
  else if h1 : a.val = 1 then .inl true
  else .inr (.inl ⟨a.val - 2, by omega⟩)

theorem hemb_zero (m r : ℕ) (C : Type) : hemb m r C 0 = .inl false := by simp [hemb]

theorem hemb_one (m r : ℕ) (C : Type) : hemb m r C 1 = .inl true := by simp [hemb]

theorem hemb_inner (m r : ℕ) (C : Type) (i : Fin m) :
    hemb m r C ⟨i.val + 2, by omega⟩ = .inr (.inl i) := by
  simp only [hemb]
  rw [dif_neg (by omega), dif_neg (by omega)]
  congr 2

theorem hemb_injective (m r : ℕ) (C : Type) : Function.Injective (hemb m r C) := by
  intro a b h
  apply Fin.ext
  unfold hemb at h
  split_ifs at h <;>
    first
    | omega
    | (simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h; omega)
    | (simp at h)

/-- Vertex `a` of copy `e` of the child as a vertex of the composite. -/
def cemb {m r : ℕ} {C : Type} (he : Fin r → Fin (m + 2) × Fin (m + 2)) (e : Fin r) :
    Bool ⊕ C → Bool ⊕ GlueV m r C
  | .inl false => hemb m r C (he e).1
  | .inl true => hemb m r C (he e).2
  | .inr c => .inr (.inr (e, c))

theorem cemb_injective {m r : ℕ} {C : Type} (he : Fin r → Fin (m + 2) × Fin (m + 2)) (e : Fin r)
    (hne : (he e).1 ≠ (he e).2) : Function.Injective (cemb (C := C) he e) := by
  have hi := hemb_injective m r C
  have hnotc : ∀ (a : Fin (m + 2)) (c : C), hemb m r C a ≠ .inr (.inr (e, c)) := by
    intro a c h
    unfold hemb at h
    split_ifs at h <;> simp at h
  rintro (s | c) (t | c') h
  · cases s <;> cases t <;> simp only [cemb] at h
    · rfl
    · exact absurd (hi h) hne
    · exact absurd (hi h).symm hne
    · rfl
  · cases s <;> exact absurd h (hnotc _ _)
  · cases t <;> exact absurd h.symm (hnotc _ _)
  · simp only [cemb, Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.2]

/-- The relation generating the composite's edges. -/
def glueRel {m r : ℕ} {C : Type} (H : SimpleGraph (Fin (m + 2)))
    (he : Fin r → Fin (m + 2) × Fin (m + 2)) (Gc : SimpleGraph (Bool ⊕ C))
    (x y : Bool ⊕ GlueV m r C) : Prop :=
  (∃ a b, H.Adj a b ∧ hemb m r C a = x ∧ hemb m r C b = y) ∨
  (∃ e a b, Gc.Adj a b ∧ cemb he e a = x ∧ cemb he e b = y)

/-- **The composite gadget**: copies of `Gc` glued on the edges `he e` of the host `H`. -/
def glue {m r : ℕ} {C : Type} (H : SimpleGraph (Fin (m + 2)))
    (he : Fin r → Fin (m + 2) × Fin (m + 2)) (Gc : SimpleGraph (Bool ⊕ C)) :
    SimpleGraph (Bool ⊕ GlueV m r C) :=
  SimpleGraph.fromRel (glueRel H he Gc)

theorem glue_hom_host {m r : ℕ} {C : Type} (H : SimpleGraph (Fin (m + 2)))
    (he : Fin r → Fin (m + 2) × Fin (m + 2)) (Gc : SimpleGraph (Bool ⊕ C)) (a b : Fin (m + 2))
    (h : H.Adj a b) : (glue H he Gc).Adj (hemb m r C a) (hemb m r C b) := by
  refine ⟨fun e => h.ne (hemb_injective m r C e), Or.inl (Or.inl ⟨a, b, h, rfl, rfl⟩)⟩

theorem glue_hom_child {m r : ℕ} {C : Type} (H : SimpleGraph (Fin (m + 2)))
    (he : Fin r → Fin (m + 2) × Fin (m + 2)) (Gc : SimpleGraph (Bool ⊕ C)) (e : Fin r)
    (hne : (he e).1 ≠ (he e).2) (a b : Bool ⊕ C) (h : Gc.Adj a b) :
    (glue H he Gc).Adj (cemb he e a) (cemb he e b) := by
  refine ⟨fun h' => h.ne (cemb_injective he e hne h'), Or.inl (Or.inr ⟨e, a, b, h, rfl, rfl⟩)⟩

/-- Weights of the composite's inner vertices. -/
def glueW {m r : ℕ} {C : Type} (wh : Fin m → ℕ) (wc : C → ℕ) : GlueV m r C → ℕ
  | .inl i => wh i
  | .inr (_, c) => wc c

theorem sum_glueW {m r : ℕ} {C : Type} [Fintype C] (wh : Fin m → ℕ) (wc : C → ℕ) :
    ∑ v : GlueV m r C, glueW wh wc v = ∑ i, wh i + r * ∑ c, wc c := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [glueW]

/-! ## Profiles -/

/-- **The profile of a gadget**: every acyclic `S` has inner weight `≤ P (u ∈ S) (v ∈ S)`. -/
def ProfA {C : Type} [Fintype C] [DecidableEq C] (G : SimpleGraph (Bool ⊕ C)) (w : C → ℕ)
    (P : Bool → Bool → ℕ) : Prop :=
  ∀ S : Finset (Bool ⊕ C), IsAcyclicSet G S →
    ∑ c, (if (.inr c : Bool ⊕ C) ∈ S then w c else 0) ≤
      P (decide ((.inl false : Bool ⊕ C) ∈ S)) (decide ((.inl true : Bool ⊕ C) ∈ S))

/-- **The gluing calculus.** -/
theorem glue_prof {m r : ℕ} {C : Type} [Fintype C] [DecidableEq C]
    (H : SimpleGraph (Fin (m + 2))) (he : Fin r → Fin (m + 2) × Fin (m + 2))
    (hne : ∀ e, (he e).1 ≠ (he e).2) (Gc : SimpleGraph (Bool ⊕ C)) (wc : C → ℕ)
    (P : Bool → Bool → ℕ) (hP : ProfA Gc wc P) (wh : Fin m → ℕ) (P' : Bool → Bool → ℕ)
    (hhost : ∀ T : Finset (Fin (m + 2)), IsAcyclicSet H T →
      ∑ i : Fin m, (if (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ∈ T then wh i else 0) +
        ∑ e : Fin r, P (decide ((he e).1 ∈ T)) (decide ((he e).2 ∈ T)) ≤
          P' (decide ((0 : Fin (m + 2)) ∈ T)) (decide ((1 : Fin (m + 2)) ∈ T))) :
    ProfA (glue H he Gc) (glueW wh wc) P' := by
  intro S hS
  set T : Finset (Fin (m + 2)) := univ.filter fun a => hemb m r C a ∈ S
  have hT : IsAcyclicSet H T :=
    acyclic_comap _ (hemb_injective m r C) (glue_hom_host H he Gc) hS
  have hmemT : ∀ a, a ∈ T ↔ hemb m r C a ∈ S := fun a => by simp [T]
  have key := hhost T hT
  -- the child copies
  have hchild : ∀ e : Fin r, ∑ c, (if (.inr (.inr (e, c)) : Bool ⊕ GlueV m r C) ∈ S
      then wc c else 0) ≤ P (decide ((he e).1 ∈ T)) (decide ((he e).2 ∈ T)) := by
    intro e
    have h := hP (univ.filter fun a => cemb he e a ∈ S)
      (acyclic_comap _ (cemb_injective he e (hne e)) (glue_hom_child H he Gc e (hne e)) hS)
    simp only [mem_filter, mem_univ, true_and] at h
    simp only [cemb] at h
    have e1 : decide ((he e).1 ∈ T) = decide (hemb m r C (he e).1 ∈ S) := decide_eq_decide.2 (hmemT _)
    have e2 : decide ((he e).2 ∈ T) = decide (hemb m r C (he e).2 ∈ S) := decide_eq_decide.2 (hmemT _)
    rw [e1, e2]
    exact h
  -- split the sum
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hhosts : ∑ i : Fin m, (if (.inr (.inl i) : Bool ⊕ GlueV m r C) ∈ S
      then glueW (r := r) wh wc (.inl i) else 0) =
      ∑ i : Fin m, (if (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ∈ T then wh i else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hmemT, hemb_inner, glueW]
  have h0 : ((Sum.inl false : Bool ⊕ GlueV m r C) ∈ S) ↔ ((0 : Fin (m + 2)) ∈ T) := by
    rw [hmemT, hemb_zero]
  have h1 : ((Sum.inl true : Bool ⊕ GlueV m r C) ∈ S) ↔ ((1 : Fin (m + 2)) ∈ T) := by
    rw [hmemT, hemb_one]
  rw [hhosts, decide_eq_decide.2 h0, decide_eq_decide.2 h1]
  refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum fun e _ => hchild e) _) key

/-! ## Concrete hosts: the kernel enumeration -/

/-- What the kernel enumeration of a piece proves, keeping the sub-piece terms. -/
theorem host_of_check {n : Nat} {E : List (Nat × Nat)} {W : List Nat} (terms tab : List Nat)
    (o : List (Nat × List (List Nat))) (ks : List Kid)
    (hterms : subN (kidTerms ks) (terms ++ o.map Prod.fst) = true)
    (hcyc : orderCyc n E o = true) (hen : enum1 W ks tab terms o terms [] = true)
    (F : Finset (Fin n)) (hF : IsAcyclicSet (gOf n E) F) :
    lsum W (inF F) (o.map Prod.fst) + kidsVal (inF F) ks ≤ tabAt tab (stB (inF F) terms) := by
  rw [lsum_map_fst]
  rcases enum1_sound W ks tab terms o (inF F) terms [] hen with h | ⟨p, hp, c, hc, hz⟩
  · have e1 : kidsVal (fun x => (memN x [] || (memN x terms && inF F x)) ||
        (memN x (o.map Prod.fst) && inF F x)) ks = kidsVal (inF F) ks := by
      refine kidsVal_congr _ fun t ht => ?_
      have := (subN_iff _ _).1 hterms t ht
      rw [List.mem_append] at this
      rcases this with ht' | ht'
      · simp [memN, (memN_iff t terms).2 ht']
      · simp [memN, (memN_iff t _).2 ht']
    have e2 : stB (fun x => memN x [] || (memN x terms && inF F x)) terms = stB (inF F) terms :=
      stB_congr terms fun t ht => by simp [memN, (memN_iff t terms).2 ht]
    rw [e1, e2] at h
    exact h
  · exfalso
    refine not_isAcyclic_of_cycOk (orderCyc_mem hcyc p hp c hc) (fun z hzc hzn => ?_) hF
    have := hz z hzc
    have hTz : inF F z = true := by
      revert this; simp only [memN, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    obtain ⟨_, hzF⟩ := inF_iff.1 hTz
    simpa using hzF

/-- The state index of two terminals: `[b0] + 2 [b1]` (as `stB`). -/
def idx (b0 b1 : Bool) : Nat := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0)

theorem lsum_eq_sum (W : List Nat) (T : Nat → Bool) :
    ∀ l : List Nat, lsum W T l = (l.map fun x => if T x then wOf W x else 0).sum
  | [] => rfl
  | x :: xs => by simp [lsum, lsum_eq_sum W T xs]

theorem kidsVal_eq_sum (f : Nat → Bool) :
    ∀ ks : List Kid, kidsVal f ks = (ks.map fun k => tabAt k.tab (stB f k.terms)).sum
  | [] => rfl
  | k :: ks => by simp [kidsVal, kidsVal_eq_sum f ks]

theorem inF_val {n : Nat} (F : Finset (Fin n)) (a : Fin n) : inF F a.val = decide (a ∈ F) := by
  simp [inF, a.2]

theorem sum_map_range (g : ℕ → ℕ) : ∀ m, ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range g m,
      Finset.sum_range_succ]
    simp

/-- The kids of a concrete host: one per glued edge, all with the same table. -/
def hostKids {m r : ℕ} (he : Fin r → Fin (m + 2) × Fin (m + 2)) (offs : List Nat) : List Kid :=
  (List.finRange r).map fun e => ⟨[(he e).1.val, (he e).2.val], offs⟩

/-- The host order lists the inner vertices `2, …, m + 1` in this order. -/
def hostVerts (m : ℕ) : List Nat := (List.range m).map (· + 2)

/-- **A concrete host, checked by the kernel**, in the form needed by `glue_prof`. -/
theorem host_check {m r : ℕ} (Eh : List (Nat × Nat)) (Wh : List Nat)
    (he : Fin r → Fin (m + 2) × Fin (m + 2)) (offs tabc : List Nat)
    (o : List (Nat × List (List Nat))) (ho : o.map Prod.fst = hostVerts m)
    (hterms : subN (kidTerms (hostKids he offs)) ([0, 1] ++ o.map Prod.fst) = true)
    (hcyc : orderCyc (m + 2) Eh o = true)
    (hen : enum1 Wh (hostKids he offs) tabc [0, 1] o [0, 1] [] = true)
    (T : Finset (Fin (m + 2))) (hT : IsAcyclicSet (gOf (m + 2) Eh) T) :
    ∑ i : Fin m, (if (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ∈ T then wOf Wh (i.val + 2) else 0) +
      ∑ e : Fin r, tabAt offs (idx (decide ((he e).1 ∈ T)) (decide ((he e).2 ∈ T))) ≤
        tabAt tabc (idx (decide ((0 : Fin (m + 2)) ∈ T)) (decide ((1 : Fin (m + 2)) ∈ T))) := by
  have h := host_of_check (W := Wh) [0, 1] tabc o _ hterms hcyc hen T hT
  rw [ho, lsum_eq_sum, kidsVal_eq_sum] at h
  have e1 : ((hostVerts m).map fun x => if inF T x then wOf Wh x else 0).sum =
      ∑ i : Fin m, (if (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ∈ T then wOf Wh (i.val + 2) else 0) := by
    rw [hostVerts, List.map_map, sum_map_range, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := inF_val T ⟨i.val + 2, by omega⟩
    simp only at this
    simp only [Function.comp_apply, this, decide_eq_true_eq]
  have e2 : ((hostKids he offs).map fun k => tabAt k.tab (stB (inF T) k.terms)).sum =
      ∑ e : Fin r, tabAt offs (idx (decide ((he e).1 ∈ T)) (decide ((he e).2 ∈ T))) := by
    rw [hostKids, List.map_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp [stB, inF_val, idx]
  have e3 : stB (inF T) [0, 1] = idx (decide ((0 : Fin (m + 2)) ∈ T)) (decide ((1 : Fin (m + 2)) ∈ T)) := by
    have h0 := inF_val T (0 : Fin (m + 2))
    have h1 := inF_val T (1 : Fin (m + 2))
    simp only [Fin.val_zero] at h0
    rw [Fin.val_one] at h1
    simp only [stB, h0, h1, idx]
    split_ifs <;> simp
  rw [e1, e2, e3] at h
  exact h

/-- **The gluing calculus for a concrete host** (profiles `s + offs[idx]`). -/
theorem glue_prof_off {m r : ℕ} {C : Type} [Fintype C] [DecidableEq C] (Eh : List (Nat × Nat))
    (Wh : List Nat) (he : Fin r → Fin (m + 2) × Fin (m + 2)) (hne : ∀ e, (he e).1 ≠ (he e).2)
    (Gc : SimpleGraph (Bool ⊕ C)) (wc : C → ℕ) (s : ℕ) (offs tabc : List Nat)
    (o : List (Nat × List (List Nat))) (ho : o.map Prod.fst = hostVerts m)
    (hterms : subN (kidTerms (hostKids he offs)) ([0, 1] ++ o.map Prod.fst) = true)
    (hcyc : orderCyc (m + 2) Eh o = true)
    (hen : enum1 Wh (hostKids he offs) tabc [0, 1] o [0, 1] [] = true)
    (hP : ProfA Gc wc (fun b0 b1 => s + tabAt offs (idx b0 b1))) :
    ProfA (glue (gOf (m + 2) Eh) he Gc) (glueW (fun i : Fin m => wOf Wh (i.val + 2)) wc)
      (fun b0 b1 => r * s + tabAt tabc (idx b0 b1)) := by
  refine glue_prof _ he hne Gc wc _ hP _ _ fun T hT => ?_
  have h := host_check Eh Wh he offs tabc o ho hterms hcyc hen T hT
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

end Bkkp.Pl
