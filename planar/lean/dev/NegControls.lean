import PlanarBkkp.Main

/-!
# Negative controls

Each check below is the one used in a proof, run on corrupted data; the kernel must return
`false`. (Run: `lake env lean dev/NegControls.lean` in the build directory.)
-/

namespace Bkkp.Pl

open Fam

/-! ## `N25` (Milestone 1) -/

-- the root bound lowered from `M = 13` to `12`
example : enum1 N25.wts (N25.kids.map Prod.snd) [12] [] N25.ordRoot [] [] = false := by
  decide +kernel
-- the `W` profile with `C` lowered from `2` to `1`
example : enum1 N25.wts [] [5, 4, 4, 1] [0, 1] N25.ord1 [0, 1] [] = false := by decide +kernel
-- the `W` profile with doubled weights
example : enum1 (N25.wts.map (· * 2)) [] N25.tab1 [0, 1] N25.ord1 [0, 1] [] = false := by
  decide +kernel
-- the cycle certificates without the edge set
example : orderCyc 25 [] N25.ord1 = false := by decide +kernel
-- a bad drawing: two vertices swapped
example : (genB ((N25.pos.set 2 (getQ N25.pos 20)).set 20 (getQ N25.pos 2)) 25 N25.edges &&
    sepB ((N25.pos.set 2 (getQ N25.pos 20)).set 20 (getQ N25.pos 2)) N25.edges N25.edges) =
    false := by decide +kernel
-- a cover with a non-forest (all vertices) in place of the first forest
example : forestsOk 25 N25.edges ((List.range 25, 1) :: N25.cover.tail) = false := by
  decide +kernel
-- the cover with a larger denominator does not cover every vertex
example : allLt (fun v => Nat.ble (N25.coverD + 1) (covAt N25.cover v)) 25 = false := by
  decide +kernel

/-! ## The family (Milestone 3) -/

-- host tables lowered by one in the `C` entry
example : enum1 wtsW (hostKids heW [0, 0, 0, 0]) [5, 4, 4, 1] [0, 1] ordW [0, 1] [] = false := by
  decide +kernel
example : enum1 wtsQ (hostKids heQ [5, 4, 4, 2]) [29, 25, 25, 21] [0, 1] ordQ [0, 1] [] = false := by
  decide +kernel
example : enum1 wtsB0 (hostKids heB [29, 25, 25, 22]) [92, 90, 90, 88] [0, 1] ordB0 [0, 1] [] =
    false := by decide +kernel
example : enum1 wtsBs (hostKids heB [3, 1, 1, 0]) [14, 12, 12, 10] [0, 1] ordBs [0, 1] [] =
    false := by decide +kernel
-- the step host with the pole `q` weighted `8` instead of `7`
example : enum1 (wtsBs.set 6 8) (hostKids heB [3, 1, 1, 0]) [14, 12, 12, 11] [0, 1] ordBs [0, 1]
    [] = false := by decide +kernel
-- a cycle certificate using a missing edge (`34`)
example : orderCyc (5 + 2) (edgesB.erase (3, 4)) ordB0 = false := by decide +kernel
-- bad drawing: the pole `q` moved above `p`
example : hostOk (5 + 2) K (posB.set 6 (0, 9500)) edgesB lensSpk funSpk = false := by
  decide +kernel
-- no separating functionals
example : hostOk (5 + 2) K posB edgesB lensSpk [] = false := by decide +kernel
example : hostOk (5 + 2) K posB edgesB lensRim [] = false := by decide +kernel
-- a spoke lens widened (side corners moved by 2000, same midpoint)
example : hostOk (5 + 2) K posB edgesB
    (lensSpk.set 0 (6, 2, (1807, 5889), (1993, 1111))) funSpk = false := by decide +kernel

end Bkkp.Pl
