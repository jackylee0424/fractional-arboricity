import G5Bkkp.CheckSound
import G5Bkkp.Data

/-!
# The block B11: kernel-checked per-state facts

`B = gOf 13 EB` is the block of `girth5/witnesses/B11.json`: terminals `0`, `1`
(the hubs) and inner vertices `2 … 12`. For a vertex set `S` of the block let `c` be the number
of inner vertices in `S` and `n7` the number of those among `6 … 12`.

`block_facts`: for every acyclic `S`,
* no terminal in `S`: `c < 9`, or `c = 9` and `n7 ≥ 5`;
* exactly one terminal: `c < 8`, or `c = 8` and `n7 ≥ 4`;
* both terminals: `c < 8`, or `c = 8` and `n7 ≥ 5`; and if moreover `0` and `1` are not joined
  in `B[S]`: `c < 7`, or `c = 7` and `n7 ≥ 5`.

Proof: `enumG` enumerates all `2^13` subsets in the order `0, …, 12` (pruned when a listed
cycle closes; the listed cycles are checked by `orderCyc`), and the leaf test `blockLeaf`
checks the bounds, using a listed hub-to-hub path (checked by `allPaths`) where the split bound
fails. `block_bounds` turns this into weight bounds for the weights `wB k` of every `k ≥ 3`.
-/

namespace Bkkp.G5

open Bkkp Bkkp.Pl Finset

/-- The block B11 (terminals `0`, `1`). -/
abbrev B : SimpleGraph (Fin 13) := gOf 13 EB

theorem ordB_cyc : orderCyc 13 EB ordB = true := by decide +kernel
theorem pathsB_ok : allPaths 13 EB pathsB = true := by decide +kernel
theorem ordB_fst : ordB.map Prod.fst = List.range 13 := by decide +kernel
theorem enumB_ok : enumG (blockLeaf pathsB) ordB [] = true := by decide +kernel

/-! ## Lists versus finsets -/

/-- `1` if `lo ≤ x < hi`, else `0`. -/
def ind (lo hi x : Nat) : Nat := if lo ≤ x ∧ x < hi then 1 else 0

theorem cntIn_eq (lo hi : Nat) : ∀ l, cntIn lo hi l = (l.map (ind lo hi)).sum
  | [] => rfl
  | x :: xs => by
    rw [cntIn, cntIn_eq lo hi xs, List.map_cons, List.sum_cons, Nat.add_eq]
    congr 1
    simp only [ind, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

theorem sum_filter_range (T : Nat → Bool) (g : Nat → Nat) : ∀ n : Nat,
    (((List.range n).filter T).map g).sum = ∑ i ∈ Finset.range n, if T i then g i else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      sum_filter_range T g n, Finset.sum_range_succ]
    by_cases h : T n <;> simp [h]

theorem sum_inF {n : Nat} (S : Finset (Fin n)) (g : Nat → Nat) :
    (((List.range n).filter (inF S)).map g).sum = ∑ a ∈ S, g a.val := by
  rw [sum_filter_range, ← Fin.sum_univ_eq_sum_range (fun i => if inF S i then g i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext a
  simp [inF]

theorem mem_filter_inF {n : Nat} (S : Finset (Fin n)) (z : Nat) :
    z ∈ (List.range n).filter (inF S) ↔ ∃ h : z < n, (⟨z, h⟩ : Fin n) ∈ S := by
  rw [List.mem_filter, List.mem_range, inF_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩⟩

/-! ## The per-state facts -/

/-- The number of vertices `a ∈ S` with `lo ≤ a < 13`. -/
def cnt (S : Finset (Fin 13)) (lo : Nat) : Nat := ∑ a ∈ S, ind lo 13 a.val

theorem goodB_iff (N m c n7 : Nat) : goodB N m c n7 = true ↔ c < N ∨ (c = N ∧ m ≤ n7) := by
  simp [goodB, Nat.blt_eq, Nat.ble_eq]

theorem block_facts (S : Finset (Fin 13)) (hS : IsAcyclicSet B S) :
    ((0 : Fin 13) ∉ S → (1 : Fin 13) ∉ S → goodB 9 5 (cnt S 2) (cnt S 6) = true) ∧
    ((0 : Fin 13) ∈ S → (1 : Fin 13) ∉ S → goodB 8 4 (cnt S 2) (cnt S 6) = true) ∧
    ((0 : Fin 13) ∉ S → (1 : Fin 13) ∈ S → goodB 8 4 (cnt S 2) (cnt S 6) = true) ∧
    ∀ (h0 : (0 : Fin 13) ∈ S) (h1 : (1 : Fin 13) ∈ S),
      goodB 8 5 (cnt S 2) (cnt S 6) = true ∧
      (¬ (B.induce (S : Set (Fin 13))).Reachable ⟨0, h0⟩ ⟨1, h1⟩ →
        goodB 7 5 (cnt S 2) (cnt S 6) = true) := by
  rcases enumG_sound (blockLeaf pathsB) (inF S) ordB [] enumB_ok with ⟨p, hp, c, hc, hz⟩ | h
  · exfalso
    refine not_isAcyclic_of_cycOk (orderCyc_mem ordB_cyc p hp c hc) (fun z hz' hzn => ?_) hS
    rcases hz z hz' with h | ⟨-, h⟩
    · simp at h
    · obtain ⟨h', hm⟩ := inF_iff.1 h
      simpa using hm
  rw [List.nil_append, ordB_fst] at h
  have e2 : cntIn 2 13 ((List.range 13).filter (inF S)) = cnt S 2 := by
    rw [cntIn_eq, sum_inF]; rfl
  have e6 : cntIn 6 13 ((List.range 13).filter (inF S)) = cnt S 6 := by
    rw [cntIn_eq, sum_inF]; rfl
  have m0 : memN 0 ((List.range 13).filter (inF S)) = true ↔ (0 : Fin 13) ∈ S := by
    rw [memN_iff, mem_filter_inF]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by decide, h⟩⟩
  have m1 : memN 1 ((List.range 13).filter (inF S)) = true ↔ (1 : Fin 13) ∈ S := by
    rw [memN_iff, mem_filter_inF]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by decide, h⟩⟩
  have g75 : goodB 7 5 (cnt S 2) (cnt S 6) = true → goodB 8 5 (cnt S 2) (cnt S 6) = true := by
    rw [goodB_iff, goodB_iff]; omega
  simp only [blockLeaf, e2, e6] at h
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_⟩
  · rw [← m0, Bool.not_eq_true] at h0; rw [← m1, Bool.not_eq_true] at h1
    simpa [h0, h1] using h
  · rw [← m0] at h0; rw [← m1, Bool.not_eq_true] at h1
    simpa [h0, h1] using h
  · rw [← m0, Bool.not_eq_true] at h0; rw [← m1] at h1
    simpa [h0, h1] using h
  · have h0' := m0.2 h0
    have h1' := m1.2 h1
    simp only [h0', h1', if_true, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, hp⟩
    · exact ⟨g75 h, fun _ => h⟩
    · refine ⟨h, fun hn => absurd ?_ hn⟩
      obtain ⟨P, hP, hPs⟩ := anyCyc_sound _ _ hp
      have := reach_of_pathOk (S := (S : Set (Fin 13))) (allPaths_mem pathsB_ok P hP)
        (fun z hz hzn => by
          obtain ⟨_, hm⟩ := (mem_filter_inF S z).1 (hPs z hz)
          simpa using hm) (by decide) (by decide) h0 h1
      exact this

/-! ## Weight bounds -/

/-- The weights of the block's vertices for parameter `k`: `0` on the terminals, `2k` on
`2 … 5`, `2k - 1` on `6 … 12`. -/
def wB (k : Nat) (a : Fin 13) : Nat := if a.val < 2 then 0 else if a.val < 6 then 2 * k else 2 * k - 1

theorem wB_add (k : Nat) (hk : 1 ≤ k) (a : Fin 13) :
    wB k a + ind 6 13 a.val = 2 * k * ind 2 13 a.val := by
  have := a.isLt
  unfold wB ind
  split_ifs <;> omega

theorem sum_wB_add (k : Nat) (hk : 1 ≤ k) (S : Finset (Fin 13)) :
    (∑ a ∈ S, wB k a) + cnt S 6 = 2 * k * cnt S 2 := by
  rw [cnt, cnt, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => wB_add k hk a

theorem bound_of_good {k N m c n7 W : Nat} (hg : goodB N m c n7 = true) (hW : W + n7 = 2 * k * c)
    (hm : m ≤ 2 * k) : W + m ≤ 2 * k * N := by
  rcases (goodB_iff N m c n7).1 hg with h | ⟨rfl, h⟩
  · have : 2 * k * (c + 1) ≤ 2 * k * N := Nat.mul_le_mul_left _ h
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · omega

/-- **The block bounds** for every `k ≥ 3`, with `W = Σ_{a ∈ S} wB k a`. -/
theorem block_bounds (k : Nat) (hk : 3 ≤ k) (S : Finset (Fin 13)) (hS : IsAcyclicSet B S) :
    ((0 : Fin 13) ∉ S → (1 : Fin 13) ∉ S → (∑ a ∈ S, wB k a) + 5 ≤ 2 * k * 9) ∧
    ((0 : Fin 13) ∈ S → (1 : Fin 13) ∉ S → (∑ a ∈ S, wB k a) + 4 ≤ 2 * k * 8) ∧
    ((0 : Fin 13) ∉ S → (1 : Fin 13) ∈ S → (∑ a ∈ S, wB k a) + 4 ≤ 2 * k * 8) ∧
    ∀ (h0 : (0 : Fin 13) ∈ S) (h1 : (1 : Fin 13) ∈ S),
      (∑ a ∈ S, wB k a) + 5 ≤ 2 * k * 8 ∧
      (¬ (B.induce (S : Set (Fin 13))).Reachable ⟨0, h0⟩ ⟨1, h1⟩ →
        (∑ a ∈ S, wB k a) + 5 ≤ 2 * k * 7) := by
  obtain ⟨f1, f2, f3, f4⟩ := block_facts S hS
  have hW := sum_wB_add k (by omega) S
  refine ⟨fun h0 h1 => bound_of_good (f1 h0 h1) hW (by omega),
    fun h0 h1 => bound_of_good (f2 h0 h1) hW (by omega),
    fun h0 h1 => bound_of_good (f3 h0 h1) hW (by omega), fun h0 h1 => ?_⟩
  exact ⟨bound_of_good (f4 h0 h1).1 hW (by omega),
    fun hn => bound_of_good ((f4 h0 h1).2 hn) hW (by omega)⟩

end Bkkp.G5
