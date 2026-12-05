import Bkkp.Statement

/-!
# Kernel-checkable certificates on `Fin n`

* `graphOf edges`: the simple graph on `Fin n` with the given edge list.
* `cliqueFree_of_colouring`: a proper 2-colouring rules out triangles.
* `not_isAcyclic_of_c4`: a 4-cycle inside `S` makes `G.induce S` cyclic.
* `weight_le_of_check`: if every vertex set either has weight `≤ D` or contains one of the
  listed 4-cycles (`subsetCheck`, a pruned enumeration evaluated by the kernel), then every
  acyclic set has weight `≤ D`.
-/

namespace Bkkp

open Finset

/-! ### Graphs from edge lists -/

/-- The simple graph on `Fin n` whose edges are the pairs in `edges` (in either order). -/
def graphOf {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (edges : List (Fin n × Fin n)) : DecidableRel (graphOf edges).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

theorem cliqueFree_of_colouring {V : Type*} (G : SimpleGraph V) (col : V → Bool)
    (h : ∀ u v, G.Adj u v → col u ≠ col v) : G.CliqueFree 3 := by
  have hc : G.Colorable 2 := ⟨SimpleGraph.Coloring.mk
    (fun v => if col v then (1 : Fin 2) else 0) (by
      intro u v huv
      have := h u v huv
      cases hu : col u <;> cases hv : col v <;> simp_all)⟩
  exact hc.cliqueFree (by norm_num)

/-! ### A 4-cycle is not a forest -/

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

/-- `c` is a 4-cycle `[a, b, c, d]` of `G` (as a Boolean, for the kernel). -/
def c4ok {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (Fin n) → Bool
  | [a, b, c, d] => decide (G.Adj a b) && decide (G.Adj b c) && decide (G.Adj c d) &&
      decide (G.Adj d a) && decide (a ≠ c) && decide (b ≠ d)
  | _ => false

theorem not_isAcyclic_of_c4ok {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Set (Fin n)} {l : List (Fin n)} (hl : c4ok G l = true) (hS : ∀ v ∈ l, v ∈ S) :
    ¬ (G.induce S).IsAcyclic := by
  match l, hl with
  | [a, b, c, d], hl =>
    simp only [c4ok, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hda⟩, hac⟩, hbd⟩ := hl
    exact not_isAcyclic_of_c4 (hS a (by simp)) (hS b (by simp)) (hS c (by simp))
      (hS d (by simp)) hab hbc hcd hda hac hbd

/-! ### The subset enumeration -/

/-- Pruned enumeration of all subsets of the vertices in `rest` (with their weights), on top of
the already chosen vertices `chosen` of total weight `s`. A branch succeeds as soon as even
taking all remaining vertices keeps the weight at most `D`, or `chosen` contains one of the
`cycles`. -/
def subsetCheck {n : ℕ} (D : ℕ) (cycles : List (List (Fin n))) :
    List (Fin n × ℕ) → List (Fin n) → ℕ → Bool
  | [], chosen, s => decide (s ≤ D) || cycles.any fun c => c.all fun x => decide (x ∈ chosen)
  | (v, wv) :: rest, chosen, s =>
      decide (s + wv + (rest.map Prod.snd).sum ≤ D) ||
      (cycles.any fun c => c.all fun x => decide (x ∈ chosen)) ||
      (subsetCheck D cycles rest chosen s && subsetCheck D cycles rest (v :: chosen) (s + wv))

lemma sum_filter_le {α : Type*} (l : List (α × ℕ)) (p : α × ℕ → Bool) :
    ((l.filter p).map Prod.snd).sum ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h] <;> omega

/-- Soundness of `subsetCheck`: for every set `T`, either the vertices of `rest` in `T` add at
most `D - s`, or some cycle lies in `chosen ∪ T`. -/
theorem subsetCheck_sound {n : ℕ} (D : ℕ) (cycles : List (List (Fin n))) (T : Finset (Fin n)) :
    ∀ (rest : List (Fin n × ℕ)) (chosen : List (Fin n)) (s : ℕ),
      subsetCheck D cycles rest chosen s = true →
      s + ((rest.filter fun p => decide (p.1 ∈ T)).map Prod.snd).sum ≤ D ∨
        ∃ c ∈ cycles, ∀ x ∈ c, x ∈ chosen ∨ x ∈ T
  | [], chosen, s, h => by
    simp only [subsetCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.all_eq_true] at h
    rcases h with h | ⟨c, hc, h⟩
    · left; simpa using h
    · right; exact ⟨c, hc, fun x hx => Or.inl (h x hx)⟩
  | (v, wv) :: rest, chosen, s, h => by
    simp only [subsetCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.all_eq_true] at h
    rcases h with (h | ⟨c, hc, h⟩) | ⟨h1, h2⟩
    · left
      have := sum_filter_le rest (fun p => decide (p.1 ∈ T))
      by_cases hv : v ∈ T <;> simp [hv] <;> omega
    · right; exact ⟨c, hc, fun x hx => Or.inl (h x hx)⟩
    · by_cases hv : v ∈ T
      · rcases subsetCheck_sound D cycles T rest (v :: chosen) (s + wv) h2 with h | ⟨c, hc, h⟩
        · left; simp [hv]; omega
        · right; refine ⟨c, hc, fun x hx => ?_⟩
          rcases h x hx with h | h
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inr hv
            · exact Or.inl h
          · exact Or.inr h
      · rcases subsetCheck_sound D cycles T rest chosen s h1 with h | h
        · left; simpa [List.filter_cons, hv] using h
        · right; exact h

/-- **The finite check.** If `order` lists every vertex once, the listed cycles are 4-cycles of
`G`, and `subsetCheck` succeeds, then every acyclic vertex set has weight at most `D`. -/
theorem weight_le_of_check {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℕ) (D : ℕ) (cycles : List (List (Fin n))) (order : List (Fin n))
    (hord : order.Nodup ∧ ∀ v, v ∈ order)
    (hcyc : ∀ c ∈ cycles, c4ok G c = true)
    (hcheck : subsetCheck D cycles (order.map fun v => (v, w v)) [] 0 = true)
    (F : Finset (Fin n)) (hF : IsAcyclicSet G F) : ∑ v ∈ F, w v ≤ D := by
  rcases subsetCheck_sound D cycles F _ [] 0 hcheck with h | ⟨c, hc, h⟩
  · have e : ((order.map fun v => (v, w v)).filter fun p => decide (p.1 ∈ F)).map Prod.snd =
        (order.filter fun v => decide (v ∈ F)).map w := by
      rw [List.filter_map, List.map_map]; rfl
    have e2 : (order.filter fun v => decide (v ∈ F)).toFinset = F := by
      ext v; simp [hord.2 v]
    rw [e, ← List.sum_toFinset w (hord.1.filter _), e2, Nat.zero_add] at h
    exact h
  · exfalso
    refine not_isAcyclic_of_c4ok (hcyc c hc) (fun v hv => ?_) hF
    simpa using h v hv

end Bkkp
