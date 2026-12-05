import SupBkkp.Statement

/-!
# The nested-twins family `G(D,k)`

`supremum/PROOF.md`, "Construction (nested twins)". A *gadget of height `j`* on a terminal
pair `(p, q)`:

* `T_0`: `k` new vertices ("singles"), each adjacent to `p` and `q`;
* `T_{j+1}`: `k` blocks; block `i` is a new pair `(a_i, b_i)`, both adjacent to `p` and `q`,
  plus a copy of `T_j` on the terminal pair `(a_i, b_i)`.

`G(D,k)` is the hub pair together with `T_{D-1}` on it.

## Encoding

* `Gd k j` is the vertex type of `T_j` (terminals excluded):
  `Gd k 0 = Fin k` (the singles) and `Gd k (j+1) = Fin k × (Bool ⊕ Gd k j)`: a vertex of block
  `i` is either the pair vertex `(i, inl s)` (`s = false` for `a_i`, `true` for `b_i`) or a
  vertex `(i, inr g)` of the inner copy of `T_j`.
* `TV k j = Bool ⊕ Gd k j` is the gadget together with its two terminals `inl false`,
  `inl true`. Note `Gd k (j+1) = Fin k × TV k j`: block `i` is a copy of `TV k j`, whose
  terminals are the block's pair.
* `tgraph k j : SimpleGraph (TV k j)`: a terminal is adjacent to exactly the *top* vertices
  (`isTop`: all singles of `T_0`; the pair vertices `(i, inl s)` of `T_{j+1}`), and two
  vertices `(i, t)`, `(i', t')` of `T_{j+1}` are adjacent iff `i = i'` and `t ~ t'` in
  `tgraph k j`.
* `G(D,k) = tgraph k (D - 1)` (`famGraph D k`).

## Weights (`supremum/PROOF.md`, "Weights", times `(2D+1) k^D`)

A vertex at depth `h` (hubs at depth 0, singles at depth `D`) has weight `k^(D-h)`.
Recursively: `wT k j` gives the terminals `k^(j+1)`, and the vertices of block `i` of
`T_{j+1}` get the weights `wT k j` of their copy of `TV k j` (`wG_succ`). The total is
`(2j+3) k^(j+1) = (2D+1) k^D` (`sum_wT`).
-/

namespace Bkkp.Sup

open Finset

/-- Vertices of a gadget of height `j` (terminals excluded). -/
def Gd (k : ℕ) : ℕ → Type
  | 0 => Fin k
  | j + 1 => Fin k × (Bool ⊕ Gd k j)

/-- A gadget of height `j` together with its two terminals `inl false`, `inl true`. -/
abbrev TV (k j : ℕ) : Type := Bool ⊕ Gd k j

instance instFintypeGd (k : ℕ) : ∀ j, Fintype (Gd k j)
  | 0 => inferInstanceAs (Fintype (Fin k))
  | j + 1 => by
      letI := instFintypeGd k j
      exact inferInstanceAs (Fintype (Fin k × (Bool ⊕ Gd k j)))

instance instDecEqGd (k : ℕ) : ∀ j, DecidableEq (Gd k j)
  | 0 => inferInstanceAs (DecidableEq (Fin k))
  | j + 1 => by
      letI := instDecEqGd k j
      exact inferInstanceAs (DecidableEq (Fin k × (Bool ⊕ Gd k j)))

/-- The top vertices of a gadget: those adjacent to the terminals. -/
def isTop (k : ℕ) : ∀ j, Gd k j → Prop
  | 0, _ => True
  | _ + 1, g => (g : Fin k × (Bool ⊕ _)).2.isLeft

/-- Adjacency in a gadget with its terminals. -/
def tadj (k : ℕ) : ∀ j, TV k j → TV k j → Prop
  | _, .inl _, .inl _ => False
  | j, .inl _, .inr g => isTop k j g
  | j, .inr g, .inl _ => isTop k j g
  | 0, .inr _, .inr _ => False
  | j + 1, .inr g, .inr g' =>
      (g : Fin k × (Bool ⊕ Gd k j)).1 = (g' : Fin k × (Bool ⊕ Gd k j)).1 ∧
        tadj k j (g : Fin k × (Bool ⊕ Gd k j)).2 (g' : Fin k × (Bool ⊕ Gd k j)).2

@[simp] lemma tadj_inl_inl (k j : ℕ) (s t : Bool) :
    tadj k j (.inl s) (.inl t) ↔ False := by
  cases j <;> rfl

@[simp] lemma tadj_inl_inr (k j : ℕ) (s : Bool) (g : Gd k j) :
    tadj k j (.inl s) (.inr g) ↔ isTop k j g := by
  cases j <;> rfl

@[simp] lemma tadj_inr_inl (k j : ℕ) (s : Bool) (g : Gd k j) :
    tadj k j (.inr g) (.inl s) ↔ isTop k j g := by
  cases j <;> rfl

@[simp] lemma tadj_zero_inr_inr (k : ℕ) (g g' : Gd k 0) :
    tadj k 0 (.inr g) (.inr g') ↔ False := Iff.rfl

@[simp] lemma tadj_succ_inr_inr (k j : ℕ) (i i' : Fin k) (t t' : TV k j) :
    tadj k (j + 1) (.inr ((i, t) : Fin k × TV k j)) (.inr ((i', t') : Fin k × TV k j)) ↔
      i = i' ∧ tadj k j t t' := Iff.rfl

@[simp] lemma isTop_zero (k : ℕ) (g : Gd k 0) : isTop k 0 g ↔ True := Iff.rfl

@[simp] lemma isTop_succ_inl (k j : ℕ) (i : Fin k) (s : Bool) :
    isTop k (j + 1) ((i, .inl s) : Fin k × TV k j) ↔ True := by
  simp [isTop]

@[simp] lemma isTop_succ_inr (k j : ℕ) (i : Fin k) (g : Gd k j) :
    isTop k (j + 1) ((i, .inr g) : Fin k × TV k j) ↔ False := by
  simp [isTop]

lemma tadj_symm (k : ℕ) : ∀ j (u v : TV k j), tadj k j u v → tadj k j v u
  | j, .inl _, .inl _, h => by simp at h
  | j, .inl _, .inr _, h => by simpa using h
  | j, .inr _, .inl _, h => by simpa using h
  | 0, .inr _, .inr _, h => by simp at h
  | j + 1, .inr (i, t), .inr (i', t'), h => by
      rw [tadj_succ_inr_inr] at h ⊢
      exact ⟨h.1.symm, tadj_symm k j t t' h.2⟩

lemma tadj_irrefl (k : ℕ) : ∀ j (u : TV k j), ¬ tadj k j u u
  | j, .inl _ => by simp
  | 0, .inr _ => by simp
  | j + 1, .inr (_, t) => by
      rw [tadj_succ_inr_inr]
      exact fun h => tadj_irrefl k j t h.2

/-- Vertex `t` of the copy of `TV k j` in block `i` of `T_{j+1}`. (An `abbrev` with a type
ascription, so that the implicit type of `Sum.inr` is `Gd k (j+1)` wherever it is used.) -/
abbrev bv {k j : ℕ} (i : Fin k) (t : TV k j) : TV k (j + 1) :=
  Sum.inr ((i, t) : Fin k × TV k j)

/-- The gadget of height `j` with its terminals, as a simple graph. -/
def tgraph (k j : ℕ) : SimpleGraph (TV k j) where
  Adj := tadj k j
  symm := fun u v h => tadj_symm k j u v h
  loopless := ⟨fun u h => tadj_irrefl k j u h⟩

/-- **The family**: `G(D,k)` is the hub pair with a gadget of height `D - 1` (for `D ≥ 1`). -/
abbrev famGraph (D k : ℕ) : SimpleGraph (TV k (D - 1)) := tgraph k (D - 1)

instance decIsTop (k : ℕ) : ∀ j (g : Gd k j), Decidable (isTop k j g)
  | 0, _ => isTrue trivial
  | _ + 1, g => inferInstanceAs (Decidable ((g : Fin k × (Bool ⊕ _)).2.isLeft = true))

instance decTadj (k : ℕ) : ∀ j (u v : TV k j), Decidable (tadj k j u v)
  | _, .inl _, .inl _ => isFalse (by simp)
  | j, .inl _, .inr g => decidable_of_iff _ (tadj_inl_inr k j _ g).symm
  | j, .inr g, .inl _ => decidable_of_iff _ (tadj_inr_inl k j _ g).symm
  | 0, .inr _, .inr _ => isFalse (by simp)
  | j + 1, .inr (i, t), .inr (i', t') => by
      letI := decTadj k j t t'
      exact decidable_of_iff _ (tadj_succ_inr_inr k j i i' t t').symm

instance (k j : ℕ) : DecidableRel (tgraph k j).Adj := fun u v => decTadj k j u v

/-! ### Bipartite: an explicit proper 2-colouring (by depth parity) -/

/-- Colour of a gadget vertex: top vertices `true`, and alternating with the depth. -/
def gcol (k : ℕ) : ∀ j, Gd k j → Bool
  | 0, _ => true
  | _ + 1, (_, .inl _) => true
  | j + 1, (_, .inr g) => !gcol k j g

/-- Colour of a vertex of `TV k j`: terminals `false`. -/
def tcol (k j : ℕ) : TV k j → Bool
  | .inl _ => false
  | .inr g => gcol k j g

lemma gcol_succ (k j : ℕ) (i : Fin k) (t : TV k j) :
    gcol k (j + 1) ((i, t) : Fin k × TV k j) = !tcol k j t := by
  cases t <;> rfl

lemma isTop_gcol (k : ℕ) : ∀ j (g : Gd k j), isTop k j g → gcol k j g = true
  | 0, _, _ => rfl
  | _ + 1, (_, .inl _), _ => rfl
  | _ + 1, (_, .inr _), h => by simp at h

lemma tcol_proper (k : ℕ) : ∀ j (u v : TV k j), tadj k j u v → tcol k j u ≠ tcol k j v
  | j, .inl _, .inl _, h => by simp at h
  | j, .inl _, .inr g, h => by
      simp only [tadj_inl_inr] at h
      simp [tcol, isTop_gcol k j g h]
  | j, .inr g, .inl _, h => by
      simp only [tadj_inr_inl] at h
      simp [tcol, isTop_gcol k j g h]
  | 0, .inr _, .inr _, h => by simp at h
  | j + 1, .inr (i, t), .inr (i', t'), h => by
      rw [tadj_succ_inr_inr] at h
      have := tcol_proper k j t t' h.2
      show gcol k (j + 1) ((i, t) : Fin k × TV k j) ≠ gcol k (j + 1) ((i', t') : Fin k × TV k j)
      rw [gcol_succ, gcol_succ]
      cases ht : tcol k j t <;> cases ht' : tcol k j t' <;> simp_all

/-- **`G(D,k)` is bipartite** (2-colourable), via the explicit colouring `tcol`. -/
theorem tgraph_colorable (k j : ℕ) : (tgraph k j).Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (fun v => if tcol k j v then (1 : Fin 2) else 0) (by
    intro u v huv
    have := tcol_proper k j u v huv
    cases hu : tcol k j u <;> cases hv : tcol k j v <;> simp_all)⟩

theorem tgraph_cliqueFree (k j : ℕ) : (tgraph k j).CliqueFree 3 :=
  (tgraph_colorable k j).cliqueFree (by norm_num)

/-! ### Weights -/

/-- Weights of gadget vertices: singles `1`; the pair of a block of `T_{j+1}` gets `k^(j+1)`. -/
def wG (k : ℕ) : ∀ j, Gd k j → ℕ
  | 0, _ => 1
  | j + 1, (_, .inl _) => k ^ (j + 1)
  | j + 1, (_, .inr g) => wG k j g

/-- Weights of `TV k j`: terminals `k^(j+1)`. -/
def wT (k j : ℕ) : TV k j → ℕ
  | .inl _ => k ^ (j + 1)
  | .inr g => wG k j g

lemma wG_succ (k j : ℕ) (i : Fin k) (t : TV k j) :
    wG k (j + 1) ((i, t) : Fin k × TV k j) = wT k j t := by
  cases t <;> rfl

/-- Sum over the gadget vertices of `T_{j+1}`, block by block. -/
lemma sum_Gd_succ {M : Type*} [AddCommMonoid M] (k j : ℕ) (f : Gd k (j + 1) → M) :
    ∑ g, f g = ∑ i : Fin k, ∑ t : TV k j, f ((i, t) : Fin k × TV k j) :=
  Fintype.sum_prod_type (f := (f : Fin k × TV k j → M))

/-- Total weight of a gadget of height `j`: `(2j+1) k^(j+1)`. -/
lemma sum_wG (k : ℕ) : ∀ j, ∑ g : Gd k j, wG k j g = (2 * j + 1) * k ^ (j + 1)
  | 0 => by
      show ∑ _g : Fin k, 1 = _
      simp
  | j + 1 => by
      rw [sum_Gd_succ]
      simp_rw [wG_succ]
      have h : ∀ i : Fin k, ∑ t : TV k j, wT k j t = (2 * j + 3) * k ^ (j + 1) := by
        intro i
        rw [Fintype.sum_sum_type]
        simp only [wT, sum_wG k j]
        simp
        ring
      rw [Finset.sum_congr rfl fun i _ => h i]
      simp
      ring

/-- Total weight of `G(D,k)` (with `D = j + 1`): `(2D+1) k^D`. -/
lemma sum_wT (k j : ℕ) : ∑ v : TV k j, wT k j v = (2 * j + 3) * k ^ (j + 1) := by
  rw [Fintype.sum_sum_type]
  simp only [wT, sum_wG k j]
  simp
  ring

end Bkkp.Sup
