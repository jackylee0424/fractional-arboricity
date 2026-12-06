import G5Bkkp.Main

/-!
# Negative controls: the kernel checks reject corrupted data

Run after a build (in the build directory, `ulimit -s unlimited`):
`lake env lean --tstack=4000000 dev/NegControls.lean`. Every `example` must compile; each shows
that a check used by the proof returns `false` on corrupted input.
-/

namespace Bkkp.G5.NegControls

open Bkkp Bkkp.Pl Bkkp.G5 Bkkp.G5.G7

/-! ## A 4-cycle added -/

/-- The block with the edge `2-4` added has the 4-cycle `2 7 9 4`: the girth check of the
block (as used in `B_sq`) fails. -/
example : ¬ (∀ a b c d : Fin 13, (gOf 13 (EB ++ [(2, 4)])).Adj a b →
    (gOf 13 (EB ++ [(2, 4)])).Adj b c → (gOf 13 (EB ++ [(2, 4)])).Adj c d →
    (gOf 13 (EB ++ [(2, 4)])).Adj d a → a ≠ c → b ≠ d → False) := by
  decide +kernel

/-- The witness with the edge `3-19` added (4-cycle `0 3 19 14`) is no longer `G_7`: the
isomorphism check fails, so neither the girth nor the forest bound transfers. -/
example : ¬ (∀ u v : Fin 79, (Gk 7).Adj (dec u) (dec v) ↔ (gOf 79 (E79 ++ [(3, 19)])).Adj u v) := by
  decide +kernel

/-- A block vertex adjacent to both hubs (edge `0-2` added) breaks `B_hubs`. -/
example : ¬ (∀ a : Fin 13, (gOf 13 (EB ++ [(0, 2)])).Adj 0 a → (gOf 13 (EB ++ [(0, 2)])).Adj 1 a →
    False) := by
  decide +kernel

/-! ## A raised weight -/

/-- Raising the weight of vertex 5 (from 14 to 15, i.e. `2/173` to `15/1211`) breaks the
weight identification with `wG 7`. -/
example : ¬ (∀ v : Fin 79, wOf (W79.set 5 15) v.val = wG 7 (iso v)) := by
  decide +kernel

/-- The block bounds are tight: claiming one less in any state makes the enumeration fail. -/
def leafTight (st : Nat) (paths : List (List Nat)) (ch : List Nat) : Bool :=
  let c := cntIn 2 13 ch
  let n7 := cntIn 6 13 ch
  if memN 0 ch then
    if memN 1 ch then (if st = 3 then goodB 7 6 c n7 else goodB 7 5 c n7) ||
      ((if st = 4 then goodB 8 6 c n7 else goodB 8 5 c n7) && anyCyc ch paths)
    else (if st = 1 then goodB 8 5 c n7 else goodB 8 4 c n7)
  else
    if memN 1 ch then (if st = 2 then goodB 8 5 c n7 else goodB 8 4 c n7)
    else (if st = 0 then goodB 9 6 c n7 else goodB 9 5 c n7)

example : enumG (leafTight 5 pathsB) ordB [] = true := by decide +kernel  -- unchanged: passes
example : enumG (leafTight 0 pathsB) ordB [] = false := by decide +kernel
example : enumG (leafTight 1 pathsB) ordB [] = false := by decide +kernel
example : enumG (leafTight 2 pathsB) ordB [] = false := by decide +kernel
example : enumG (leafTight 3 pathsB) ordB [] = false := by decide +kernel
example : enumG (leafTight 4 pathsB) ordB [] = false := by decide +kernel

/-- Without the hub-to-hub path certificates the split bound cannot be shown. -/
example : enumG (blockLeaf []) ordB [] = false := by decide +kernel

/-- Dropping the cycles attached to vertex 12 makes the enumeration fail. -/
example : enumG (blockLeaf pathsB) (ordB.map fun p => if p.1 = 12 then (12, []) else p) [] =
    false := by decide +kernel

/-- A fake cycle (`[2, 3, 8, 10]`: `10 ≁ 2`) is rejected. -/
example : cycOk 13 EB [2, 3, 8, 10] = false := by decide +kernel

/-- A fake hub-to-hub path (`[0, 3, 2, 4, 1]`: `2 ≁ 4`) is rejected. -/
example : pathOk 13 EB [0, 3, 2, 4, 1] = false := by decide +kernel

/-! ## A corrupted drawing -/

/-- Vertices 0 and 2 swapped in the drawing. -/
example : (injB (Q79.set 0 (getQ Q79 2) |>.set 2 (getQ Q79 0)) 79 &&
    genB (Q79.set 0 (getQ Q79 2) |>.set 2 (getQ Q79 0)) 79 E79 &&
    sepB (Q79.set 0 (getQ Q79 2) |>.set 2 (getQ Q79 0)) E79 E79) = false := by
  decide +kernel

/-- Vertex 40 moved onto vertex 41. -/
example : injB (Q79.set 40 (getQ Q79 41)) 79 = false := by decide +kernel

end Bkkp.G5.NegControls
