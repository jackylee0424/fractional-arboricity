import PlanarBkkp.Statement

/-!
# Upper bounds: explicit fractional arborizations

* `isAcyclic_of_forestCert`: if the vertices of `l` are listed so that every vertex has at
  most one neighbour later in the list, then `l` induces a forest (the earliest vertex of a
  cycle would have two later neighbours on the cycle).
* `isFracArborization_of_list`: a list of (forest, weight) pairs gives a fractional
  arborization, with the sums computed along the list.
-/

namespace Bkkp

open Finset

variable {V : Type*} [DecidableEq V]

/-- Every vertex of `l` has at most one `G`-neighbour later in `l`. -/
def ForestCert (G : SimpleGraph V) (l : List V) : Prop :=
  ∀ u ∈ l, ∀ a ∈ l, ∀ b ∈ l, G.Adj u a → G.Adj u b →
    l.idxOf u < l.idxOf a → l.idxOf u < l.idxOf b → a = b

instance [DecidableRel (G : SimpleGraph V).Adj] (l : List V) : Decidable (ForestCert G l) := by
  unfold ForestCert; infer_instance

theorem isAcyclic_of_forestCert {G : SimpleGraph V} {l : List V} (h : ForestCert G l) :
    IsAcyclicSet G l.toFinset := by
  intro v c hc
  set S : Set V := ((l.toFinset : Finset V) : Set V)
  have memS : ∀ x : S, x.val ∈ l := fun x => by simpa [S] using x.2
  let r : S → ℕ := fun x => l.idxOf x.val
  have hr : Function.Injective r := fun x y hxy =>
    Subtype.ext ((List.idxOf_inj (memS x)).1 hxy)
  -- the vertex of the cycle with the smallest index
  obtain ⟨u, hu, hmin⟩ := c.support.toFinset.exists_min_image r ⟨_, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hu
  have hc' := hc.rotate hu
  set c' := c.rotate u hu
  have hnil : ¬ c'.Nil := hc'.not_nil
  have hsub : ∀ x ∈ c'.support, x ∈ c.support := by
    intro x hx
    rw [SimpleGraph.Walk.support_eq_cons] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hu
    · exact List.mem_of_mem_tail ((SimpleGraph.Walk.support_rotate c u hu).mem_iff.1 hx)
  have ha := c'.adj_snd hnil
  have hb := c'.adj_penultimate hnil
  have hamem : c'.snd ∈ c.support := hsub _ (c'.getVert_mem_support _)
  have hbmem : c'.penultimate ∈ c.support := hsub _ (c'.getVert_mem_support _)
  have hlt : ∀ x ∈ c.support, x ≠ u → r u < r x := fun x hx hne =>
    lt_of_le_of_ne (hmin x (by simpa using hx)) (fun e => hne (hr e).symm)
  have := h u.val (memS u) _ (memS c'.snd) _ (memS c'.penultimate) ha hb.symm
    (hlt _ hamem ha.ne.symm) (hlt _ hbmem hb.ne)
  exact hc'.snd_ne_penultimate (Subtype.ext this)

/-- The vertex-set weights given by a list of (vertex list, weight) pairs. -/
def listWeights (L : List (List V × ℝ)) (F : Finset V) : ℝ :=
  (L.map fun p => if p.1.toFinset = F then p.2 else 0).sum

theorem sum_listWeights [Fintype V] (L : List (List V × ℝ)) (s : Finset (Finset V)) :
    ∑ F ∈ s, listWeights L F = (L.map fun p => if p.1.toFinset ∈ s then p.2 else 0).sum := by
  induction L with
  | nil => simp [listWeights]
  | cons p L ih =>
    simp only [listWeights, List.map_cons, List.sum_cons, sum_add_distrib] at ih ⊢
    rw [ih, sum_ite_eq]

theorem isFracArborization_of_list [Fintype V] (G : SimpleGraph V) (L : List (List V × ℝ))
    (hnn : ∀ p ∈ L, 0 ≤ p.2) (hf : ∀ p ∈ L, ForestCert G p.1) {k : ℝ}
    (hk : (L.map fun p => p.2).sum ≤ k)
    (hcov : ∀ v, 1 ≤ (L.map fun p => if v ∈ p.1 then p.2 else 0).sum) :
    IsFracArborization G k (listWeights L) := by
  refine ⟨fun F => ?_, fun F hF => ?_, ?_, fun v => ?_⟩
  · refine List.sum_nonneg fun t ht => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    split_ifs
    · exact hnn p hp
    · exact le_rfl
  · by_contra hF'
    apply hF
    refine List.sum_eq_zero fun t ht => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    split_ifs with he
    · exact absurd (he ▸ isAcyclic_of_forestCert (hf p hp)) hF'
    · rfl
  · rw [sum_listWeights]; simpa using hk
  · rw [sum_listWeights]; simpa using hcov v

lemma sum_map_cast_div {α : Type*} (l : List α) (f : α → ℕ) (c : ℝ) :
    (l.map fun p => (f p : ℝ) / c).sum = ((l.map f).sum : ℝ) / c := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, add_div]

/-- A fractional arborization from forests with natural-number weights over a common
denominator `D`. -/
theorem isFracArborization_of_natList [Fintype V] (G : SimpleGraph V)
    (L : List (List V × ℕ)) (D T : ℕ) (hD : 0 < D) (hf : ∀ p ∈ L, ForestCert G p.1)
    (hT : (L.map fun p => p.2).sum = T)
    (hcov : ∀ v, D ≤ (L.map fun p => if v ∈ p.1 then p.2 else 0).sum) :
    IsFracArborization G ((T : ℝ) / D) (listWeights (L.map fun p => (p.1, (p.2 : ℝ) / D))) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine isFracArborization_of_list G _ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    positivity
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hf q hq
  · rw [List.map_map]
    have := sum_map_cast_div L (fun p => p.2) (D : ℝ)
    simp only [Function.comp_def] at this ⊢
    rw [this, hT]
  · intro v
    rw [List.map_map]
    have := sum_map_cast_div L (fun p => if v ∈ p.1 then p.2 else 0) (D : ℝ)
    have e : (fun p : List V × ℕ => if v ∈ p.1 then (p.2 : ℝ) / D else 0) =
        fun p => ((if v ∈ p.1 then p.2 else 0 : ℕ) : ℝ) / D := by
      funext p; split_ifs <;> simp
    simp only [Function.comp_def]
    rw [e, this, le_div_iff₀ hD', one_mul]
    exact_mod_cast hcov v

end Bkkp
