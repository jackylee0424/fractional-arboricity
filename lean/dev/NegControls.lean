import Bkkp.W12

/-!
Negative controls: each certificate check *rejects* a corrupted certificate, so the checks in
`W12.lean` are not vacuous. Run after a build, from `lean/` (with `ulimit -s unlimited`):
`lake env lean --tstack=4000000 dev/NegControls.lean`.
-/

open Bkkp Bkkp.W12

-- threshold 22 instead of 23: rejected (there are acyclic sets of weight 23/23)
example : subsetCheck 22 cycles (order.map fun v => (v, w v)) [] 0 = false := by decide +kernel
-- an essential cycle ([0, 2, 1, 4], the second) dropped from the certificate: rejected
example : subsetCheck 23 (cycles.eraseIdx 1) (order.map fun v => (v, w v)) [] 0 = false := by decide +kernel
-- one weight increased (vertex 11: 1 → 2): rejected
example : subsetCheck 23 cycles (order.map fun v => (v, Function.update w 11 2 v)) [] 0 = false := by
  decide +kernel
-- a 4-tuple that is not a 4-cycle of G: rejected
example : c4ok G [0, 2, 1, 6] = false := by decide +kernel
-- a degenerate "cycle" a-b-a-b: rejected
example : c4ok G [0, 2, 0, 2] = false := by decide +kernel
-- a 4-cycle is not certified as a forest
example : ¬ ForestCert G [4, 6, 5, 7] := by decide +kernel
-- a forest listed in a bad order (vertex 0 first has two later neighbours 2, 4): rejected
example : ¬ ForestCert G [0, 2, 3, 4, 5, 8, 9, 10, 11] := by decide +kernel
-- an order that misses a vertex is rejected
example : ¬ ((order.erase 11).Nodup ∧ ∀ v, v ∈ order.erase 11) := by decide +kernel
-- the drawing with vertices 0 and 11 swapped is not a plane drawing: rejected
example : ¬ (∀ u v x y, G.Adj u v → G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    let p := fun i => pos (Equiv.swap (0 : Fin 12) 11 i)
    (0 < orientZ (p u) (p v) (p x) ∧ 0 < orientZ (p u) (p v) (p y)) ∨
    (orientZ (p u) (p v) (p x) < 0 ∧ orientZ (p u) (p v) (p y) < 0) ∨
    (0 < orientZ (p x) (p y) (p u) ∧ 0 < orientZ (p x) (p y) (p v)) ∨
    (orientZ (p x) (p y) (p u) < 0 ∧ orientZ (p x) (p y) (p v) < 0)) := by decide +kernel
-- the colouring with vertex 0 recoloured is not proper: rejected
example : ¬ (∀ u v, G.Adj u v → Function.update colour 0 true u ≠ Function.update colour 0 true v) := by
  decide +kernel
