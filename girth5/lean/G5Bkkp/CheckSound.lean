import G5Bkkp.Planar
import G5Bkkp.Check

/-!
# Soundness of the kernel checkers

Copied from `planar/lean/PlanarBkkp/CheckSound.lean` (lists, `gOf`,
`isPlanar_of_checks`, `not_isAcyclic_of_cycOk`, `anyCyc_sound`, `orderCyc_mem`, `inF`); new here:

* `reach_of_pathOk`: a hub-to-hub path certificate inside `S` joins `0` and `1` in `G[S]`;
* `enumG_sound`: what the subset enumeration proves, for every membership test `T`.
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

/-! ## Cycle lists -/

theorem anyCyc_sound (ch : List Nat) : ∀ cs : List (List Nat), anyCyc ch cs = true →
    ∃ c ∈ cs, ∀ z ∈ c, z ∈ ch
  | [], h => by simp [anyCyc] at h
  | c :: cs, h => by
    simp only [anyCyc, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨c, by simp, (subN_iff ch c).1 h⟩
    · obtain ⟨c', hc', h'⟩ := anyCyc_sound ch cs h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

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

/-! ## Path certificates -/

theorem allPaths_mem {n : Nat} {E : List (Nat × Nat)} : ∀ {ps : List (List Nat)},
    allPaths n E ps = true → ∀ p ∈ ps, pathOk n E p = true
  | [], _ => by simp
  | d :: ds, h => by
    simp only [allPaths, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact allPaths_mem h.2 p hp

/-- **A valid hub-to-hub path inside `S` joins `0` and `1` in `G[S]`.** -/
theorem reach_of_pathOk {n : Nat} {E : List (Nat × Nat)} {S : Set (Fin n)} {c : List Nat}
    (hc : pathOk n E c = true) (hS : ∀ z ∈ c, ∀ h : z < n, (⟨z, h⟩ : Fin n) ∈ S)
    (h0 : 0 < n) (h1 : 1 < n) (h0S : (⟨0, h0⟩ : Fin n) ∈ S) (h1S : (⟨1, h1⟩ : Fin n) ∈ S) :
    ((gOf n E).induce S).Reachable ⟨⟨0, h0⟩, h0S⟩ ⟨⟨1, h1⟩, h1S⟩ := by
  match c, hc with
  | x :: rest, hc =>
    simp only [pathOk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hb, hx0⟩, hy1⟩, hch⟩ := hc
    have hx0' : x = 0 := beq_t.1 hx0
    have hy1' : lastN x rest = 1 := beq_t.1 hy1
    subst hx0'
    have hbelow := (allBelow_iff n _).1 hb
    have hall : ∀ z ∈ 0 :: rest, ∃ h : z < n, (⟨z, h⟩ : Fin n) ∈ S :=
      fun z hz => ⟨hbelow z hz, hS z hz _⟩
    have hl : lastN 0 rest < n := hbelow _ (lastN_mem 0 rest)
    have hlS : (⟨lastN 0 rest, hl⟩ : Fin n) ∈ S := hS _ (lastN_mem 0 rest) hl
    have hr := reach_of_chainOk (E := E) (S := S) 0 0 h0 h0 h0S h0S 0 rest hch hall h0 h0S
      hl hlS
    have hr' := hr.mono (G' := (gOf n E).induce S) sdiff_le
    convert hr' using 2; simp [pt, hy1']

/-! ## The subset enumeration -/

/-- **What `enumG` proves**: for every membership test `T` of the order's vertices, either a
listed cycle lies in the chosen vertices, or the leaf test holds for the chosen list. -/
theorem enumG_sound (leaf : List Nat → Bool) (T : Nat → Bool) :
    ∀ (o : List (Nat × List (List Nat))) (ch : List Nat), enumG leaf o ch = true →
      (∃ p ∈ o, ∃ c ∈ p.2, ∀ z ∈ c, z ∈ ch ∨ (z ∈ o.map Prod.fst ∧ T z = true)) ∨
      leaf (ch ++ (o.map Prod.fst).filter T) = true
  | [], ch, h => Or.inr (by simpa [enumG] using h)
  | p :: rest, ch, h => by
    simp only [enumG, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hT : T p.1 = true
    · rcases h2 with h2 | h2
      · obtain ⟨c, hc, hz⟩ := anyCyc_sound _ _ h2
        left
        refine ⟨p, by simp, c, hc, fun z hz' => ?_⟩
        rcases List.mem_append.1 (hz z hz') with h | h
        · exact Or.inl h
        · right
          simp only [List.mem_singleton] at h
          subst h
          exact ⟨by simp, hT⟩
      · rcases enumG_sound leaf T rest (ch ++ [p.1]) h2 with ⟨q, hq, c, hc, hz⟩ | h
        · left
          refine ⟨q, List.mem_cons_of_mem _ hq, c, hc, fun z hz' => ?_⟩
          rcases hz z hz' with h | ⟨h, hT'⟩
          · rcases List.mem_append.1 h with h | h
            · exact Or.inl h
            · right
              simp only [List.mem_singleton] at h
              subst h
              exact ⟨by simp, hT⟩
          · right
            exact ⟨by simp [h], hT'⟩
        · right
          simpa [List.filter_cons, hT, List.append_assoc] using h
    · rcases enumG_sound leaf T rest ch h1 with ⟨q, hq, c, hc, hz⟩ | h
      · left
        refine ⟨q, List.mem_cons_of_mem _ hq, c, hc, fun z hz' => ?_⟩
        rcases hz z hz' with h | ⟨h, hT'⟩
        · exact Or.inl h
        · right
          exact ⟨by simp [h], hT'⟩
      · right
        simpa [List.filter_cons, hT] using h

end Bkkp.Pl
