import G5Bkkp.Family

/-!
# The witness `G_7` (79 vertices, 126 edges)

`G79 = gOf 79 E79` is the graph of `girth5/witnesses/G7.json` (edge list
and weights copied in `Data.lean`, sha256 in its header).

* `planar`: the integer drawing `Q79`, checked by the kernel.
* `iso`: `G79 ≃g Gk 7` (vertex `0` ↦ `p`, `1` ↦ `q`, `2 + 11 i + j` ↦ inner vertex `j + 2` of
  copy `i`), kernel-checked on all 79² pairs; the JSON weights (times 1211) are `wG 7`.
* `five_le_egirth`: from `Family.five_le_egirth` through the isomorphism.
* `weight_le`: every acyclic set has weight `≤ 847` (out of 1211), from `Family.weight_le`.
* `lower`: `va_f(G79) ≥ 1211/847 = 173/121`, both forms.
-/

namespace Bkkp.G5.G7

open Bkkp Bkkp.Pl Finset

/-- The witness graph, from the JSON edge list. -/
abbrev G79 : SimpleGraph (Fin 79) := gOf 79 E79

theorem planar : IsPlanar G79 :=
  gOf_planar (Q := Q79) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Vertex numbering of `G7.json` → `GV 7`. -/
def dec (v : Fin 79) : GV 7 :=
  if v.val = 0 then .inl false else if v.val = 1 then .inl true else
    .inr (⟨(v.val - 2) / 11, by omega⟩, ⟨(v.val - 2) % 11, by omega⟩)

/-- `GV 7` → vertex numbering. -/
def enc : GV 7 → Fin 79
  | .inl b => if b then 1 else 0
  | .inr (i, j) => ⟨2 + 11 * i.val + j.val, by omega⟩

theorem enc_dec : ∀ v, enc (dec v) = v := by decide +kernel
theorem dec_enc : ∀ x, dec (enc x) = x := by decide +kernel

def eqv : Fin 79 ≃ GV 7 := ⟨dec, enc, enc_dec, dec_enc⟩

theorem adj_iff : ∀ u v : Fin 79, (Gk 7).Adj (dec u) (dec v) ↔ G79.Adj u v := by
  decide +kernel

/-- **`G79` is `G_7`.** -/
def iso : G79 ≃g Gk 7 := ⟨eqv, fun {u v} => adj_iff u v⟩

theorem wts : ∀ v : Fin 79, wOf W79 v.val = wG 7 (iso v) := by decide +kernel

theorem five_le_egirth : 5 ≤ G79.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h := SimpleGraph.le_egirth.1 (Bkkp.G5.five_le_egirth 7) _ (w.map iso.toEmbedding.toHom)
    ((SimpleGraph.Walk.map_isCycle_iff_of_injective iso.injective).2 hw)
  rwa [SimpleGraph.Walk.length_map] at h

/-- **Every acyclic set of `G79` has weight at most 847** (out of 1211). -/
theorem weight_le (F : Finset (Fin 79)) (hF : IsAcyclicSet G79 F) :
    ∑ v ∈ F, wOf W79 v.val ≤ 847 := by
  have hF' : IsAcyclicSet (Gk 7) (F.map iso.toEquiv.toEmbedding) := by
    let f : (Gk 7).induce (F.map iso.toEquiv.toEmbedding : Set (GV 7)) →g
        G79.induce (F : Set (Fin 79)) :=
      { toFun := fun x => ⟨iso.symm x.1, by
          have h := x.2
          rw [Finset.mem_coe, Finset.mem_map_equiv] at h
          exact h⟩
        map_rel' := fun h => iso.symm.map_adj_iff.2 h }
    exact hF.comap f (fun a b h => Subtype.ext (iso.symm.injective (congrArg Subtype.val h)))
  have h := Bkkp.G5.weight_le 7 (by norm_num) _ hF'
  rw [Finset.sum_map] at h
  have e : ∑ v ∈ F, wOf W79 v.val = ∑ v ∈ F, wG 7 (iso.toEquiv.toEmbedding v) :=
    sum_congr rfl fun v _ => wts v
  rw [e]
  omega

theorem total : ∑ v : Fin 79, wOf W79 v.val = 1211 := by
  have h := total_wG 7 (by norm_num)
  have e : ∑ v : Fin 79, wOf W79 v.val = ∑ x, wG 7 x := by
    rw [← Equiv.sum_comp iso.toEquiv]
    exact sum_congr rfl fun v _ => wts v
  rw [e]
  omega

/-- **`va_f(G79) ≥ 173/121`** for every fractional arborization, in both forms. -/
theorem lower : (∀ c x, IsFracArborization G79 c x → (173 / 121 : ℝ) ≤ c) ∧
    (∀ c φ, IsMeasureArborization G79 c φ → (173 / 121 : ℝ) ≤ c) := by
  set y : Fin 79 → ℝ := fun v => (wOf W79 v.val : ℝ)
  have hy : ∀ v, 0 ≤ y v := fun v => by positivity
  have hM : ∀ F : Finset (Fin 79), IsAcyclicSet G79 F → ∑ v ∈ F, y v ≤ (847 : ℝ) := by
    intro F hF
    have := weight_le F hF
    simp only [y]
    exact_mod_cast this
  have hsum : ∑ v, y v = 1211 := by
    simp only [y]
    exact_mod_cast total
  have fin : ∀ c : ℝ, ∑ v, y v ≤ c * 847 → (173 / 121 : ℝ) ≤ c := by
    intro c hc
    rw [hsum] at hc
    linarith
  refine ⟨fun c x hx => fin c (sum_le_of_fracArborization hy (by norm_num) hM hx),
    fun c φ hφ => fin c (sum_le_of_measureArborization hy (by norm_num) hM ?_ hφ)⟩
  rw [hsum]; norm_num

theorem le_fracVertexArboricity : (173 / 121 : ℝ) ≤ fracVertexArboricity G79 :=
  Bkkp.le_fracVertexArboricity lower.1

theorem le_fracVertexArboricityBKKP : (173 / 121 : ℝ) ≤ fracVertexArboricityBKKP G79 :=
  Bkkp.le_fracVertexArboricityBKKP lower.2

end Bkkp.G5.G7
