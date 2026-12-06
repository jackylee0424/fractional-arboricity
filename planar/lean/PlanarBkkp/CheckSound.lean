import PlanarBkkp.Planar
import PlanarBkkp.Forest
import PlanarBkkp.Check

/-!
# Soundness of the kernel checkers

* `isPlanar_of_checks` (copied from `bip/lean/GwBip/PlanarB.lean` of the `planar-fvs-lp-gap` repository): the Boolean
  drawing checks give a straight-line plane drawing.
* `not_isAcyclic_of_cycOk`: a valid cycle certificate inside `S` makes `G[S]` cyclic. The
  closing edge `xy` would be a bridge of the forest `G[S]`
  (`isAcyclic_iff_forall_adj_isBridge`), but the listed walk joins `x` and `y` without it.
* `enum2_sound`, `enum1_sound`: what the pruned enumeration proves, for every Boolean
  membership test `T`.
* `prof_of_check`: **a piece's profile.** If the enumeration of a piece succeeds and its
  sub-pieces satisfy their profiles, then every acyclic `F` has weight
  `Σ_{inner vertices of the piece in F} w ≤ tab[state of F on the terminals]`.
* `weight_le_of_root`: the root piece (no terminals, `tab = [M]`) covering every vertex once
  gives `Σ_{v ∈ F} w v ≤ M` for every acyclic `F`.
* `isFracArborization_of_forests`: a checked list of forests gives an explicit fractional
  arborization (an upper bound on `va_f`).
-/

namespace Bkkp.Pl

open Finset

/-! ## Lists -/

@[simp] theorem beq_t {x y : Nat} : Nat.beq x y = true ↔ x = y :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl x⟩

@[simp] theorem beq_f {x y : Nat} : Nat.beq x y = false ↔ x ≠ y := by
  rw [← Bool.not_eq_true, beq_t]

theorem memN_iff (x : Nat) : ∀ l, memN x l = true ↔ x ∈ l
  | [] => by simp [memN]
  | y :: ys => by
    simp only [memN, List.mem_cons]
    by_cases h : x = y
    · subst h; simp
    · have : Nat.beq x y = false := beq_f.2 h
      simp only [this, Bool.false_eq_true, if_false, memN_iff x ys, h, false_or]

theorem memN_cons (x y : Nat) (ys : List Nat) : memN x (y :: ys) = (Nat.beq x y || memN x ys) := by
  simp only [memN]
  cases Nat.beq x y <;> simp

theorem subN_iff (m : List Nat) : ∀ l, subN l m = true ↔ ∀ x ∈ l, x ∈ m
  | [] => by simp [subN]
  | x :: xs => by
    simp only [subN, List.mem_cons, forall_eq_or_imp]
    by_cases h : memN x m = true
    · rw [if_pos h, subN_iff m xs, ← memN_iff]; simp [h]
    · rw [if_neg h, ← memN_iff]; simp [h]

theorem nodupN_iff : ∀ l : List Nat, nodupN l = true ↔ l.Nodup
  | [] => by simp [nodupN]
  | x :: xs => by
    simp only [nodupN, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, nodupN_iff xs]
    rw [Bool.eq_false_iff, Ne, memN_iff]

theorem allLt_iff (p : Nat → Bool) : ∀ n, allLt p n = true ↔ ∀ i < n, p i = true
  | 0 => by simp [allLt]
  | n + 1 => by
    simp only [allLt, Bool.and_eq_true, allLt_iff p n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem allBelow_iff (n : Nat) : ∀ l, allBelow n l = true ↔ ∀ x ∈ l, x < n
  | [] => by simp [allBelow]
  | x :: xs => by simp [allBelow, allBelow_iff n xs, Nat.blt_eq]

theorem memP_iff (a b : Nat) : ∀ E : List (Nat × Nat), memP a b E = true ↔ (a, b) ∈ E
  | [] => by simp [memP]
  | e :: es => by
    simp only [memP, List.mem_cons]
    by_cases h : e.1 = a ∧ e.2 = b
    · have : (Nat.beq e.1 a && Nat.beq e.2 b) = true := by simp [h.1, h.2]
      simp only [this, if_true, true_iff]
      left; rw [← h.1, ← h.2]
    · have : (Nat.beq e.1 a && Nat.beq e.2 b) = false := by
        rw [Bool.eq_false_iff]; intro h'; simp at h'; exact h h'
      simp only [this, Bool.false_eq_true, if_false, memP_iff a b es]
      constructor
      · exact Or.inr
      · rintro (h' | h')
        · exact absurd (by rw [← h']; exact ⟨rfl, rfl⟩) h
        · exact h'

theorem adjN_iff (E : List (Nat × Nat)) (u v : Nat) :
    adjN E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp [adjN, memP_iff]

theorem adjN_symm (E : List (Nat × Nat)) (u v : Nat) : adjN E u v = adjN E v u := by
  simp only [adjN, Bool.or_comm]

/-! ## Graphs from edge lists -/

/-- The simple graph on `Fin n` whose edges are the pairs in `E` (in either order). -/
def gOf (n : Nat) (E : List (Nat × Nat)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)
  symm := fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : Nat) (E : List (Nat × Nat)) : DecidableRel (gOf n E).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)))

theorem gOf_adj {n : Nat} {E : List (Nat × Nat)} {u v : Fin n} :
    (gOf n E).Adj u v ↔ u.val ≠ v.val ∧ adjN E u.val v.val = true := by
  rw [adjN_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (Fin.ext h), h2⟩, fun ⟨h1, h2⟩ => ⟨fun h => h1 (by rw [h]), h2⟩⟩

/-! ## Planarity (copied from `bip/lean/GwBip/PlanarB.lean` of the `planar-fvs-lp-gap` repository) -/

theorem orientI_eq (a b c : Int × Int) : orientI a b c = orientZ a b c := rfl

theorem sepI_iff (u v x y : Int × Int) : sepI u v x y = true ↔ SepZ u v x y := by
  simp only [sepI, SepZ, orientI_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    or_assoc]

theorem genB_sound (Q : List (Int × Int)) (n : Nat) : ∀ E : List (Nat × Nat), genB Q n E = true →
    ∀ e ∈ E, ∀ w < n, w ≠ e.1 → w ≠ e.2 → orientZ (getQ Q e.1) (getQ Q e.2) (getQ Q w) ≠ 0
  | [], _ => by simp
  | e :: es, h => by
    simp only [genB, Bool.and_eq_true] at h
    intro f hf w hw h1 h2
    rcases List.mem_cons.1 hf with rfl | hf
    · have := (allLt_iff _ n).1 h.1 w hw
      simp only [Bool.or_eq_true, beq_t, h1, h2, false_or, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq] at this
      rw [← orientI_eq]; exact this
    · exact genB_sound Q n es h.2 f hf w hw h1 h2

theorem sepOne_sound (Q : List (Int × Int)) (e : Nat × Nat) : ∀ E : List (Nat × Nat),
    sepOne Q e E = true → ∀ f ∈ E, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      SepZ (getQ Q e.1) (getQ Q e.2) (getQ Q f.1) (getQ Q f.2)
  | [], _ => by simp
  | g :: gs, h => by
    simp only [sepOne, Bool.and_eq_true] at h
    intro f hf h1 h2 h3 h4
    rcases List.mem_cons.1 hf with rfl | hf
    · have := h.1
      simp only [Bool.or_eq_true, beq_t, h1, h2, h3, h4, false_or] at this
      exact (sepI_iff _ _ _ _).1 this
    · exact sepOne_sound Q e gs h.2 f hf h1 h2 h3 h4

theorem sepB_sound (Q : List (Int × Int)) (E : List (Nat × Nat)) : ∀ es : List (Nat × Nat),
    sepB Q E es = true → ∀ e ∈ es, ∀ f ∈ E, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      SepZ (getQ Q e.1) (getQ Q e.2) (getQ Q f.1) (getQ Q f.2)
  | [], _ => by simp
  | g :: gs, h => by
    simp only [sepB, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact sepOne_sound Q e E h.1
    · exact sepB_sound Q E gs h.2 e he

/-- **Planarity from the Boolean checks.** -/
theorem isPlanar_of_checks {n : Nat} (G : SimpleGraph (Fin n)) (E : List (Nat × Nat))
    (Q : List (Int × Int))
    (hE : ∀ u v, G.Adj u v → (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)
    (hinj : injB Q n = true) (hgen : genB Q n E = true) (hsep : sepB Q E E = true) :
    IsPlanar G := by
  have hgen' := genB_sound Q n E hgen
  have hsep' := sepB_sound Q E E hsep
  refine ⟨_, isPlaneDrawing_of_cert G (fun v => getQ Q v.val) ?_ ?_ ?_⟩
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

/-- Planarity of `gOf n E` from the Boolean checks. -/
theorem gOf_planar {n : Nat} {E : List (Nat × Nat)} {Q : List (Int × Int)}
    (hinj : injB Q n = true) (hgen : genB Q n E = true) (hsep : sepB Q E E = true) :
    IsPlanar (gOf n E) :=
  isPlanar_of_checks _ E Q (fun _ _ h => h.2) hinj hgen hsep

/-! ## Cycle certificates -/

theorem lastN_mem : ∀ (a : Nat) (l : List Nat), lastN a l ∈ a :: l
  | a, [] => by simp [lastN]
  | _, b :: bs => by
    simp only [lastN]
    exact List.mem_cons_of_mem _ (lastN_mem b bs)

section cycles

variable {n : Nat} {E : List (Nat × Nat)} {S : Set (Fin n)}

/-- The point of `S` with value `z`. -/
def pt (S : Set (Fin n)) (z : Nat) (h : z < n) (hS : (⟨z, h⟩ : Fin n) ∈ S) : S := ⟨⟨z, h⟩, hS⟩

/-- A chain avoiding the edge `xy` connects its ends in `G[S]` minus `xy`. -/
theorem reach_of_chainOk (x y : Nat) (hx : x < n) (hy : y < n) (hxS : (⟨x, hx⟩ : Fin n) ∈ S)
    (hyS : (⟨y, hy⟩ : Fin n) ∈ S) :
    ∀ (a : Nat) (l : List Nat), chainOk E x y a l = true →
      (∀ z ∈ a :: l, ∃ h : z < n, (⟨z, h⟩ : Fin n) ∈ S) →
      ∀ ha haS hb hbS, (((gOf n E).induce S) \ SimpleGraph.fromEdgeSet
        {s(pt S x hx hxS, pt S y hy hyS)}).Reachable (pt S a ha haS) (pt S (lastN a l) hb hbS)
  | a, [], _, _, ha, haS, hb, hbS => by
    simp only [lastN]
    rfl
  | a, b :: bs, h, hall, ha, haS, hc, hcS => by
    simp only [chainOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hab, hne⟩, hsame⟩, hrest⟩ := h
    obtain ⟨hb, hbS⟩ := hall b (by simp)
    have step : (((gOf n E).induce S) \ SimpleGraph.fromEdgeSet
        {s(pt S x hx hxS, pt S y hy hyS)}).Adj (pt S a ha haS) (pt S b hb hbS) := by
      rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, ?_⟩
      · show (gOf n E).Adj ⟨a, ha⟩ ⟨b, hb⟩
        rw [gOf_adj]
        exact ⟨fun h' => beq_f.1 hne h', hab⟩
      · rintro ⟨hm, -⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
        simp only [pt, Subtype.mk.injEq, Fin.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sameE] at hsame
    refine (step.reachable).trans ?_
    exact reach_of_chainOk x y hx hy hxS hyS b bs hrest
      (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hb hbS hc hcS

/-- **A valid cycle certificate inside `S` makes `G[S]` cyclic.** -/
theorem not_isAcyclic_of_cycOk {c : List Nat} (hc : cycOk n E c = true)
    (hS : ∀ z ∈ c, ∀ h : z < n, (⟨z, h⟩ : Fin n) ∈ S) : ¬ ((gOf n E).induce S).IsAcyclic := by
  match c, hc with
  | x :: rest, hc =>
    simp only [cycOk, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hb, hxy⟩, hadj⟩, hch⟩ := hc
    have hbelow := (allBelow_iff n _).1 hb
    have hall : ∀ z ∈ x :: rest, ∃ h : z < n, (⟨z, h⟩ : Fin n) ∈ S :=
      fun z hz => ⟨hbelow z hz, hS z hz _⟩
    set y := lastN x rest
    have hymem := lastN_mem x rest
    have hx := hbelow x (by simp)
    have hy := hbelow y hymem
    have hxS := hS x (by simp) hx
    have hyS := hS y hymem hy
    intro hac
    have hA : ((gOf n E).induce S).Adj (pt S x hx hxS) (pt S y hy hyS) := by
      show (gOf n E).Adj ⟨x, hx⟩ ⟨y, hy⟩
      rw [gOf_adj]
      exact ⟨fun h' => beq_f.1 hxy h', hadj⟩
    have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hac hA
    rw [SimpleGraph.isBridge_iff] at hbr
    exact hbr.2 (reach_of_chainOk x y hx hy hxS hyS x rest hch hall hx hxS hy hyS)

end cycles

/-! ## The piece enumeration -/

/-- `Σ_{p ∈ o, T p.1} w(p.1)`. -/
def oSum (W : List Nat) (T : Nat → Bool) : List (Nat × List (List Nat)) → Nat
  | [] => 0
  | p :: ps => (if T p.1 then wOf W p.1 else 0) + oSum W T ps

/-- `Σ_{x ∈ l, T x} w(x)`. -/
def lsum (W : List Nat) (T : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if T x then wOf W x else 0) + lsum W T xs

theorem lsum_append (W : List Nat) (T : Nat → Bool) :
    ∀ l m : List Nat, lsum W T (l ++ m) = lsum W T l + lsum W T m
  | [], m => by simp [lsum]
  | x :: xs, m => by simp only [List.cons_append, lsum, lsum_append W T xs m]; omega

theorem lsum_map_fst (W : List Nat) (T : Nat → Bool) :
    ∀ o : List (Nat × List (List Nat)), lsum W T (o.map Prod.fst) = oSum W T o
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, lsum, oSum, lsum_map_fst W T ps]

theorem oSum_le_restW (W : List Nat) (T : Nat → Bool) :
    ∀ o : List (Nat × List (List Nat)), oSum W T o ≤ restW W o
  | [] => le_rfl
  | p :: ps => by
    simp only [oSum, restW]
    have := oSum_le_restW W T ps
    split_ifs <;> simp only [Nat.add_eq] <;> omega

theorem tabAt_le_tabMax : ∀ (tab : List Nat) (i : Nat), tabAt tab i ≤ tabMax tab
  | [], i => by simp [tabAt, tabMax]
  | x :: xs, 0 => by simp [tabAt, tabMax]
  | x :: xs, i + 1 => by
    have := tabAt_le_tabMax xs i
    simp only [tabAt, List.getD_cons_succ, tabMax] at this ⊢
    exact le_trans this (Nat.le_max_right _ _)

theorem kidsVal_le_kidsMax (f : Nat → Bool) : ∀ ks : List Kid, kidsVal f ks ≤ kidsMax ks
  | [] => le_rfl
  | k :: ks => by
    simp only [kidsVal, kidsMax, Nat.add_eq]
    have := tabAt_le_tabMax k.tab (stB f k.terms)
    have := kidsVal_le_kidsMax f ks
    omega

theorem stB_congr {f g : Nat → Bool} : ∀ ts : List Nat, (∀ t ∈ ts, f t = g t) → stB f ts = stB g ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [stB]
    rw [h t (by simp), stB_congr ts (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- All terminals of all kids. -/
def kidTerms (ks : List Kid) : List Nat := ks.flatMap Kid.terms

theorem kidsVal_congr {f g : Nat → Bool} :
    ∀ ks : List Kid, (∀ t ∈ kidTerms ks, f t = g t) → kidsVal f ks = kidsVal g ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [kidsVal]
    rw [stB_congr k.terms (fun t ht => h t (by simp [kidTerms, ht])),
      kidsVal_congr ks (fun t ht => h t (by
        simp only [kidTerms, List.flatMap_cons, List.mem_append] at ht ⊢; exact Or.inr ht))]

theorem anyCyc_sound (ch : List Nat) : ∀ cs : List (List Nat), anyCyc ch cs = true →
    ∃ c ∈ cs, ∀ z ∈ c, z ∈ ch
  | [], h => by simp [anyCyc] at h
  | c :: cs, h => by
    simp only [anyCyc, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨c, by simp, (subN_iff ch c).1 h⟩
    · obtain ⟨c', hc', h'⟩ := anyCyc_sound ch cs h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

/-- **What `enum2` proves**: for every membership test `T` of the order's vertices, either the
weight bound holds or a listed cycle is chosen. -/
theorem enum2_sound (W : List Nat) (ks : List Kid) (D : Nat) (T : Nat → Bool) :
    ∀ (o : List (Nat × List (List Nat))) (ch : List Nat) (s : Nat), enum2 W ks D o ch s = true →
      s + oSum W T o + kidsVal (fun x => memN x ch || (memN x (o.map Prod.fst) && T x)) ks ≤ D ∨
      ∃ p ∈ o, ∃ c ∈ p.2, ∀ z ∈ c, (memN z ch || (memN z (o.map Prod.fst) && T z)) = true
  | [], ch, s, h => by
    left
    simp only [enum2, Nat.ble_eq, Nat.add_eq] at h
    simpa [oSum, memN] using h
  | p :: o, ch, s, h => by
    simp only [enum2, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
    rcases h with hb | ⟨h1, h2⟩
    · left
      have := oSum_le_restW W T (p :: o)
      have := kidsVal_le_kidsMax (fun x => memN x ch || (memN x ((p :: o).map Prod.fst) && T x)) ks
      omega
    · cases hT : T p.1
      · -- `p.1 ∉ T`: the branch without `p.1`
        have hfe : ∀ x, (memN x ch || (memN x ((p :: o).map Prod.fst) && T x)) =
            (memN x ch || (memN x (o.map Prod.fst) && T x)) := by
          intro x
          simp only [List.map_cons, memN_cons]
          by_cases hx : x = p.1
          · subst hx; simp [Nat.beq_refl, hT]
          · simp [beq_f.2 hx]
        simp only [hfe]
        rcases enum2_sound W ks D T o ch s h1 with h | ⟨q, hq, c, hc, hz⟩
        · left; simp only [oSum, hT]; simpa using h
        · right; exact ⟨q, List.mem_cons_of_mem _ hq, c, hc, hz⟩
      · rcases h2 with h2 | h2
        · -- a listed cycle closes at `p.1`
          right
          obtain ⟨c, hc, hz⟩ := anyCyc_sound _ _ h2
          refine ⟨p, by simp, c, hc, fun z hzc => ?_⟩
          rcases List.mem_cons.1 (hz z hzc) with rfl | hz'
          · simp [memN_cons, Nat.beq_refl, hT]
          · simp [(memN_iff z ch).2 hz']
        · -- the branch with `p.1`
          have hfe : ∀ x, (memN x ch || (memN x ((p :: o).map Prod.fst) && T x)) =
              (memN x (p.1 :: ch) || (memN x (o.map Prod.fst) && T x)) := by
            intro x
            simp only [List.map_cons, memN_cons]
            by_cases hx : x = p.1
            · subst hx; simp [Nat.beq_refl, hT]
            · simp [beq_f.2 hx]
          simp only [hfe]
          rcases enum2_sound W ks D T o (p.1 :: ch) (s + wOf W p.1) h2 with h | ⟨q, hq, c, hc, hz⟩
          · left; simp only [oSum, hT, if_true]; omega
          · right; exact ⟨q, List.mem_cons_of_mem _ hq, c, hc, hz⟩

/-- **What `enum1` proves.** -/
theorem enum1_sound (W : List Nat) (ks : List Kid) (tab : List Nat) (terms0 : List Nat)
    (o : List (Nat × List (List Nat))) (T : Nat → Bool) :
    ∀ (ts ch : List Nat), enum1 W ks tab terms0 o ts ch = true →
      oSum W T o + kidsVal (fun x => (memN x ch || (memN x ts && T x)) ||
          (memN x (o.map Prod.fst) && T x)) ks ≤
        tabAt tab (stB (fun x => memN x ch || (memN x ts && T x)) terms0) ∨
      ∃ p ∈ o, ∃ c ∈ p.2, ∀ z ∈ c,
        ((memN z ch || (memN z ts && T z)) || (memN z (o.map Prod.fst) && T z)) = true
  | [], ch, h => by
    simp only [enum1] at h
    have := enum2_sound W ks _ T o ch 0 h
    simpa [memN] using this
  | t :: ts, ch, h => by
    simp only [enum1, Bool.and_eq_true] at h
    cases hT : T t
    · have hfe : ∀ x, (memN x ch || (memN x (t :: ts) && T x)) =
          (memN x ch || (memN x ts && T x)) := by
        intro x
        simp only [memN_cons]
        by_cases hx : x = t
        · subst hx; simp [Nat.beq_refl, hT]
        · simp [beq_f.2 hx]
      simp only [hfe]
      exact enum1_sound W ks tab terms0 o T ts ch h.1
    · have hfe : ∀ x, (memN x ch || (memN x (t :: ts) && T x)) =
          (memN x (t :: ch) || (memN x ts && T x)) := by
        intro x
        simp only [memN_cons]
        by_cases hx : x = t
        · subst hx; simp [Nat.beq_refl, hT]
        · simp [beq_f.2 hx]
      simp only [hfe]
      exact enum1_sound W ks tab terms0 o T ts (t :: ch) h.2

/-! ## Profiles of pieces -/

/-- Membership of `x` in a vertex set `F` of `Fin n`, as a Boolean on `Nat`. -/
def inF {n : Nat} (F : Finset (Fin n)) (x : Nat) : Bool :=
  if h : x < n then decide ((⟨x, h⟩ : Fin n) ∈ F) else false

theorem inF_iff {n : Nat} {F : Finset (Fin n)} {x : Nat} :
    inF F x = true ↔ ∃ h : x < n, (⟨x, h⟩ : Fin n) ∈ F := by
  unfold inF
  split_ifs with h <;> simp [h]

theorem allCyc_mem {n : Nat} {E : List (Nat × Nat)} : ∀ {cs : List (List Nat)},
    allCyc n E cs = true → ∀ c ∈ cs, cycOk n E c = true
  | [], _ => by simp
  | d :: ds, h => by
    simp only [allCyc, Bool.and_eq_true] at h
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact allCyc_mem h.2 c hc

theorem orderCyc_mem {n : Nat} {E : List (Nat × Nat)} : ∀ {o : List (Nat × List (List Nat))},
    orderCyc n E o = true → ∀ p ∈ o, ∀ c ∈ p.2, cycOk n E c = true
  | [], _ => by simp
  | q :: qs, h => by
    simp only [orderCyc, Bool.and_eq_true] at h
    intro p hp c hc
    rcases List.mem_cons.1 hp with rfl | hp
    · exact allCyc_mem h.1 c hc
    · exact orderCyc_mem h.2 p hp c hc

/-- **The profile of a piece** with inner vertices `I`, terminals `terms` and table `tab`:
every acyclic `F` has `Σ_{x ∈ I ∩ F} w(x) ≤ tab[state of F on terms]`. -/
def ProfOK (n : Nat) (E : List (Nat × Nat)) (W : List Nat) (I terms tab : List Nat) : Prop :=
  ∀ F : Finset (Fin n), IsAcyclicSet (gOf n E) F →
    lsum W (inF F) I ≤ tabAt tab (stB (inF F) terms)

/-- A piece with its sub-pieces: the sub-pieces are given by their inner vertex lists and
their `Kid` data (terminals and table). -/
theorem prof_of_check {n : Nat} {E : List (Nat × Nat)} {W : List Nat} (terms tab : List Nat)
    (o : List (Nat × List (List Nat))) (kids : List (List Nat × Kid))
    (hkids : ∀ k ∈ kids, ProfOK n E W k.1 k.2.terms k.2.tab)
    (hterms : subN (kidTerms (kids.map Prod.snd)) (terms ++ o.map Prod.fst) = true)
    (hcyc : orderCyc n E o = true)
    (hen : enum1 W (kids.map Prod.snd) tab terms o terms [] = true) :
    ProfOK n E W (o.map Prod.fst ++ kids.flatMap Prod.fst) terms tab := by
  intro F hF
  rw [lsum_append, lsum_map_fst]
  -- the sub-pieces
  have hk : lsum W (inF F) (kids.flatMap Prod.fst) ≤ kidsVal (inF F) (kids.map Prod.snd) := by
    clear hterms hen
    induction kids with
    | nil => simp [lsum, kidsVal]
    | cons k ks ih =>
      simp only [List.flatMap_cons, lsum_append, List.map_cons, kidsVal, Nat.add_eq]
      have h1 := hkids k (by simp) F hF
      have h2 := ih (fun k' hk' => hkids k' (List.mem_cons_of_mem _ hk'))
      omega
  rcases enum1_sound W (kids.map Prod.snd) tab terms o (inF F) terms [] hen with
    h | ⟨p, hp, c, hc, hz⟩
  · have e1 : kidsVal (fun x => (memN x [] || (memN x terms && inF F x)) ||
        (memN x (o.map Prod.fst) && inF F x)) (kids.map Prod.snd) =
          kidsVal (inF F) (kids.map Prod.snd) := by
      refine kidsVal_congr _ fun t ht => ?_
      have := (subN_iff _ _).1 hterms t ht
      rw [List.mem_append] at this
      rcases this with ht' | ht'
      · simp [memN, (memN_iff t terms).2 ht']
      · simp [memN, (memN_iff t _).2 ht']
    have e2 : stB (fun x => memN x [] || (memN x terms && inF F x)) terms = stB (inF F) terms :=
      stB_congr terms fun t ht => by simp [memN, (memN_iff t terms).2 ht]
    rw [e1, e2] at h
    omega
  · exfalso
    -- a listed cycle lies in `F`
    refine not_isAcyclic_of_cycOk (orderCyc_mem hcyc p hp c hc) (fun z hzc hzn => ?_) hF
    have := hz z hzc
    have hTz : inF F z = true := by
      revert this; simp only [memN, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    obtain ⟨_, hzF⟩ := inF_iff.1 hTz
    simpa using hzF

/-- **The root**: no terminals, `tab = [M]`, inner list a permutation of `0, …, n-1`. Then every
acyclic set has weight `≤ M`. -/
theorem weight_le_of_root {n : Nat} {E : List (Nat × Nat)} {W : List Nat} {I : List Nat} {M : Nat}
    (hprof : ProfOK n E W I [] [M]) (hnd : nodupN I = true) (hbelow : allBelow n I = true)
    (hlen : I.length = n) (F : Finset (Fin n)) (hF : IsAcyclicSet (gOf n E) F) :
    ∑ v ∈ F, wOf W v.val ≤ M := by
  have h := hprof F hF
  simp only [stB, tabAt, List.getD_cons_zero] at h
  have hnd' := (nodupN_iff I).1 hnd
  have hb := (allBelow_iff n I).1 hbelow
  -- `I` lists `0, …, n-1`
  have hset : I.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simpa using hb x (List.mem_toFinset.1 hx)
    · rw [List.toFinset_card_of_nodup hnd', hlen, Finset.card_range]
  have e : ∀ l : List Nat, l.Nodup →
      lsum W (inF F) l = ∑ x ∈ l.toFinset, if inF F x then wOf W x else 0 := by
    intro l hl
    induction l with
    | nil => simp [lsum]
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), lsum, ih hl.2]
  rw [e I hnd', hset, Finset.sum_range] at h
  have e2 : ∑ i : Fin n, (if inF F i.val then wOf W i.val else 0) = ∑ v ∈ F, wOf W v.val := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp [inF]
  rw [e2] at h
  exact h

/-! ## Forest covers -/

/-- `Fin.ofNat` as a total map `Nat → Fin n`. -/
def toFin (n : Nat) [NeZero n] (x : Nat) : Fin n := Fin.ofNat n x

theorem toFin_val {n : Nat} [NeZero n] {x : Nat} (h : x < n) : (toFin n x).val = x := by
  simp [toFin, Fin.ofNat, Nat.mod_eq_of_lt h]

theorem cntNb_ge_two (E : List (Nat × Nat)) (u : Nat) : ∀ (l : List Nat) (a b : Nat), a ∈ l →
    b ∈ l → a ≠ b → adjN E u a = true → adjN E u b = true → 2 ≤ cntNb E u l
  | [], a, _, ha, _, _, _, _ => by simp at ha
  | x :: xs, a, b, ha, hb, hab, hua, hub => by
    simp only [cntNb, Nat.add_eq]
    have one : ∀ c ∈ xs, adjN E u c = true → 1 ≤ cntNb E u xs := by
      intro c hc huc
      clear ha hb hab hua hub a b
      induction xs with
      | nil => simp at hc
      | cons y ys ih =>
        simp only [cntNb, Nat.add_eq]
        rcases List.mem_cons.1 hc with rfl | hc
        · simp [huc]
        · have := ih hc; omega
    by_cases hax : a = x
    · subst hax
      have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left (Ne.symm hab)
      have := one b hb' hub; simp [hua]; omega
    · have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left hax
      by_cases hbx : b = x
      · subst hbx
        have := one a ha' hua; simp [hub]; omega
      · have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left hbx
        have := cntNb_ge_two E u xs a b ha' hb' hab hua hub
        split_ifs <;> omega

/-- The forest order from `forestB`: every vertex has at most one neighbour later in the list. -/
theorem forestCert_of_forestB {n : Nat} [NeZero n] {E : List (Nat × Nat)} :
    ∀ l : List Nat, forestB E l = true → l.Nodup → (∀ x ∈ l, x < n) →
      ForestCert (gOf n E) (l.map (toFin n))
  | [], _, _, _ => by simp [ForestCert]
  | u :: us, h, hnd, hb => by
    simp only [forestB, Bool.and_eq_true, Nat.ble_eq] at h
    have hnd' := List.nodup_cons.1 hnd
    have ih := forestCert_of_forestB us h.2 hnd'.2 (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    -- injectivity of `toFin` on the list
    have hval : ∀ x ∈ u :: us, (toFin n x).val = x := fun x hx => toFin_val (hb x hx)
    have hnu : toFin n u ∉ us.map (toFin n) := by
      intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
      have := congrArg Fin.val he
      rw [hval x (List.mem_cons_of_mem _ hx), hval u (by simp)] at this
      exact hnd'.1 (this ▸ hx)
    -- the head has at most one later neighbour
    have head : ∀ a ∈ us.map (toFin n), ∀ b ∈ us.map (toFin n), (gOf n E).Adj (toFin n u) a →
        (gOf n E).Adj (toFin n u) b → a = b := by
      intro a ha b hb' hua hub
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨b', hb'', rfl⟩ := List.mem_map.1 hb'
      by_contra hne
      have hne' : a' ≠ b' := fun e => hne (by rw [e])
      rw [gOf_adj, hval u (by simp), hval a' (List.mem_cons_of_mem _ ha')] at hua
      rw [gOf_adj, hval u (by simp), hval b' (List.mem_cons_of_mem _ hb'')] at hub
      have := cntNb_ge_two E u us a' b' ha' hb'' hne' hua.2 hub.2
      omega
    intro x hx a ha b hb'' hxa hxb hia hib
    simp only [List.map_cons] at hx ha hb'' hia hib ⊢
    by_cases hxu : x = toFin n u
    · subst hxu
      rw [List.idxOf_cons_self] at hia hib
      have ha' : a ∈ us.map (toFin n) := by
        rcases List.mem_cons.1 ha with rfl | ha
        · simp at hia
        · exact ha
      have hb' : b ∈ us.map (toFin n) := by
        rcases List.mem_cons.1 hb'' with rfl | hb''
        · simp at hib
        · exact hb''
      exact head a ha' b hb' hxa hxb
    · have hx' : x ∈ us.map (toFin n) := by
        rcases List.mem_cons.1 hx with h' | h'
        · exact absurd h' hxu
        · exact h'
      rw [List.idxOf_cons_ne _ (Ne.symm hxu)] at hia hib
      have hau : a ≠ toFin n u := by
        rintro rfl; rw [List.idxOf_cons_self] at hia; omega
      have hbu : b ≠ toFin n u := by
        rintro rfl; rw [List.idxOf_cons_self] at hib; omega
      rw [List.idxOf_cons_ne _ (Ne.symm hau)] at hia
      rw [List.idxOf_cons_ne _ (Ne.symm hbu)] at hib
      have ha' : a ∈ us.map (toFin n) := (List.mem_cons.1 ha).resolve_left hau
      have hb' : b ∈ us.map (toFin n) := (List.mem_cons.1 hb'').resolve_left hbu
      exact ih x hx' a ha' b hb' hxa hxb (by omega) (by omega)

theorem forestsOk_sound {n : Nat} {E : List (Nat × Nat)} :
    ∀ L : List (List Nat × Nat), forestsOk n E L = true →
      ∀ p ∈ L, p.1.Nodup ∧ (∀ x ∈ p.1, x < n) ∧ forestB E p.1 = true
  | [], _ => by simp
  | q :: qs, h => by
    simp only [forestsOk, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨(nodupN_iff _).1 h.1.1.2, (allBelow_iff n _).1 h.1.1.1, h.1.2⟩
    · exact forestsOk_sound qs h.2 p hp

theorem covAt_eq {n : Nat} [NeZero n] (v : Fin n) : ∀ L : List (List Nat × Nat),
    (∀ p ∈ L, ∀ x ∈ p.1, x < n) →
    ((L.map fun p => (p.1.map (toFin n), p.2)).map
      fun p => if v ∈ p.1 then p.2 else 0).sum = covAt L v.val
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.map_cons, List.sum_cons, covAt, Nat.add_eq]
    rw [covAt_eq v ps (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    congr 1
    have hiff : v ∈ p.1.map (toFin n) ↔ memN v.val p.1 = true := by
      rw [memN_iff, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [toFin_val (h p (by simp) x hx)]; exact hx
      · intro hv
        exact ⟨v.val, hv, Fin.ext (toFin_val v.2)⟩
    by_cases hv : v ∈ p.1.map (toFin n)
    · simp [hv, hiff.1 hv]
    · have : memN v.val p.1 = false := by
        rw [Bool.eq_false_iff]; exact fun h' => hv (hiff.2 h')
      simp [hv, this]

/-- **A checked list of forests is a fractional arborization** with value `T / D`. -/
theorem isFracArborization_of_forests {n : Nat} [NeZero n] {E : List (Nat × Nat)}
    (L : List (List Nat × Nat)) (D T : Nat) (hD : 0 < D) (hok : forestsOk n E L = true)
    (hT : (L.map fun p => p.2).sum = T)
    (hcov : allLt (fun v => Nat.ble D (covAt L v)) n = true) :
    ∃ x, IsFracArborization (gOf n E) ((T : ℝ) / D) x := by
  have hs := forestsOk_sound L hok
  refine ⟨_, isFracArborization_of_natList (gOf n E)
    (L.map fun p => (p.1.map (toFin n), p.2)) D T hD ?_ ?_ ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, h3⟩ := hs q hq
    exact forestCert_of_forestB q.1 h3 h1 h2
  · rw [List.map_map]; exact hT
  · intro v
    rw [covAt_eq v L (fun p hp => (hs p hp).2.1)]
    have := (allLt_iff _ n).1 hcov v.val v.2
    simpa using this

end Bkkp.Pl
