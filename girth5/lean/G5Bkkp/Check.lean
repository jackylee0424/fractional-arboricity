/-!
# Kernel checkers (core Lean only, no Mathlib)

Boolean functions on `Nat` data; soundness in `G5Bkkp/CheckSound.lean`. Only Lean's prelude is
imported, so that the files evaluating the checks with `decide +kernel` stay small.

* Lists, edge lists, planarity (`injB`, `genB`, `sepB`) and cycle certificates (`cycOk`):
  copied from `planar/lean/PlanarBkkp/Check.lean` (originally from
  `bip/lean/GwBip/Elim.lean` of the `planar-fvs-lp-gap` repository).
* New here: `enumG`, an enumeration of all subsets of a vertex order, pruned when a listed
  cycle closes, with a leaf test on the chosen list; `blockLeaf`, the leaf test for the block
  B11 (per-state count bounds, and hub-to-hub path certificates).
-/

namespace Bkkp.Pl

/-! ## Lists of `Nat`s -/

/-- Membership in a list of `Nat`s. -/
def memN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memN x ys

/-- Every element of `l` is in `m`. -/
def subN (l m : List Nat) : Bool :=
  match l with
  | [] => true
  | x :: xs => if memN x m then subN xs m else false

/-- No repetitions in a list of `Nat`s. -/
def nodupN : List Nat → Bool
  | [] => true
  | x :: xs => !memN x xs && nodupN xs

/-- `p i` holds for all `i < n`. -/
def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

/-- All elements are `< n`. -/
def allBelow (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => Nat.blt x n && allBelow n xs

/-- `(a, b)` occurs in the list. -/
def memP (a b : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | e :: es => if Nat.beq e.1 a && Nat.beq e.2 b then true else memP a b es

/-- `u` and `v` are joined by a listed edge (in either orientation). -/
def adjN (E : List (Nat × Nat)) (u v : Nat) : Bool := memP u v E || memP v u E

/-- The edge list is simple: endpoints `< n`, no loops, no pair listed twice in either order. -/
def simpleB (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: es => Nat.blt e.1 n && Nat.blt e.2 n && !Nat.beq e.1 e.2 && !memP e.1 e.2 es &&
      !memP e.2 e.1 es && simpleB n es

/-! ## Planarity (integer drawing) -/

/-- Point `i` of the drawing. -/
def getQ (Q : List (Int × Int)) (i : Nat) : Int × Int := Q.getD i (0, 0)

/-- Twice the signed area of the triangle `a b c`. -/
def orientI (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The points `0, …, n-1` are pairwise distinct. -/
def injB (Q : List (Int × Int)) (n : Nat) : Bool :=
  allLt (fun i => allLt (fun j => !(getQ Q i == getQ Q j)) i) n

/-- No vertex `w < n` other than its endpoints is collinear with an edge. -/
def genB (Q : List (Int × Int)) (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: es => allLt (fun w => Nat.beq w e.1 || Nat.beq w e.2 ||
      !(orientI (getQ Q e.1) (getQ Q e.2) (getQ Q w) == 0)) n && genB Q n es

/-- Edge `uv` and edge `xy` are separated: one lies strictly on one side of the other's line. -/
def sepI (u v x y : Int × Int) : Bool :=
  (decide (0 < orientI u v x) && decide (0 < orientI u v y)) ||
  (decide (orientI u v x < 0) && decide (orientI u v y < 0)) ||
  (decide (0 < orientI x y u) && decide (0 < orientI x y v)) ||
  (decide (orientI x y u < 0) && decide (orientI x y v < 0))

/-- Edge `e` is separated from every disjoint edge of the list. -/
def sepOne (Q : List (Int × Int)) (e : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | f :: fs => (Nat.beq e.1 f.1 || Nat.beq e.1 f.2 || Nat.beq e.2 f.1 || Nat.beq e.2 f.2 ||
      sepI (getQ Q e.1) (getQ Q e.2) (getQ Q f.1) (getQ Q f.2)) && sepOne Q e fs

/-- Every two disjoint edges are separated (`es` is checked against all of `E`). -/
def sepB (Q : List (Int × Int)) (E : List (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | e :: es => sepOne Q e E && sepB Q E es

/-! ## Cycle certificates -/

/-- `{a, b} = {x, y}`. -/
def sameE (a b x y : Nat) : Bool :=
  (Nat.beq a x && Nat.beq b y) || (Nat.beq a y && Nat.beq b x)

/-- A walk `a, b, …` along edges of `E`, none of which is the edge `{x, y}`. -/
def chainOk (E : List (Nat × Nat)) (x y : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | a, b :: bs => adjN E a b && !Nat.beq a b && !sameE a b x y && chainOk E x y b bs

/-- The last element of `a :: l`. -/
def lastN : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: bs => lastN b bs

/-- A cycle certificate: `x :: rest` with last vertex `y`, `x ≠ y`, `x ~ y`, and a walk from
`x` to `y` along the list avoiding the edge `xy`. -/
def cycOk (n : Nat) (E : List (Nat × Nat)) : List Nat → Bool
  | [] => false
  | x :: rest => allBelow n (x :: rest) && !Nat.beq x (lastN x rest) &&
      adjN E x (lastN x rest) && chainOk E x (lastN x rest) x rest

/-- All listed cycles are valid. -/
def allCyc (n : Nat) (E : List (Nat × Nat)) : List (List Nat) → Bool
  | [] => true
  | c :: cs => cycOk n E c && allCyc n E cs

/-- Some listed cycle lies in `ch`. -/
def anyCyc (ch : List Nat) : List (List Nat) → Bool
  | [] => false
  | c :: cs => subN c ch || anyCyc ch cs

/-- All cycles attached to an order are valid. -/
def orderCyc (n : Nat) (E : List (Nat × Nat)) : List (Nat × List (List Nat)) → Bool
  | [] => true
  | p :: ps => allCyc n E p.2 && orderCyc n E ps

/-- The weight of vertex `v`. -/
def wOf (W : List Nat) (v : Nat) : Nat := W.getD v 0

/-! ## Subset enumeration with a leaf test -/

/-- All subsets of the vertices of `o` (on top of the chosen list `ch`, new vertices appended
at the end). A branch that adds a vertex `v` succeeds at once if one of the cycles attached to
`v` lies in the chosen vertices; a full subset must pass `leaf`. -/
def enumG (leaf : List Nat → Bool) : List (Nat × List (List Nat)) → List Nat → Bool
  | [], ch => leaf ch
  | p :: rest, ch => enumG leaf rest ch &&
      (anyCyc (ch ++ [p.1]) p.2 || enumG leaf rest (ch ++ [p.1]))

/-! ## The leaf test of the block B11 -/

/-- The number of entries `x` with `lo ≤ x < hi`. -/
def cntIn (lo hi : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add (if Nat.ble lo x && Nat.blt x hi then 1 else 0) (cntIn lo hi xs)

/-- `c < N`, or `c = N` and `m ≤ n7`. -/
def goodB (N m c n7 : Nat) : Bool := Nat.blt c N || (Nat.beq c N && Nat.ble m n7)

/-- The leaf test for a vertex set `ch` of the block (terminals `0`, `1`, inner vertices
`2 … 12`): with `c` inner vertices of which `n7` are among `6 … 12`,
* no terminal: `goodB 9 5`; one terminal: `goodB 8 4`;
* both terminals: `goodB 7 5`, or `goodB 8 5` and a listed hub-to-hub path lies in `ch`. -/
def blockLeaf (paths : List (List Nat)) (ch : List Nat) : Bool :=
  let c := cntIn 2 13 ch
  let n7 := cntIn 6 13 ch
  if memN 0 ch then
    if memN 1 ch then goodB 7 5 c n7 || (goodB 8 5 c n7 && anyCyc ch paths)
    else goodB 8 4 c n7
  else
    if memN 1 ch then goodB 8 4 c n7 else goodB 9 5 c n7

/-- A hub-to-hub path certificate: `0 :: rest`, last vertex `1`, consecutive vertices adjacent
and distinct (`chainOk` with the dummy excluded edge `{0, 0}`, which no step can equal). -/
def pathOk (n : Nat) (E : List (Nat × Nat)) : List Nat → Bool
  | [] => false
  | x :: rest => allBelow n (x :: rest) && Nat.beq x 0 && Nat.beq (lastN x rest) 1 &&
      chainOk E 0 0 x rest

/-- All listed paths are valid. -/
def allPaths (n : Nat) (E : List (Nat × Nat)) : List (List Nat) → Bool
  | [] => true
  | p :: ps => pathOk n E p && allPaths n E ps

/-! ## Short cycles of the block -/

/-- No triangle and no 4-cycle `a b c d` (with `a ≠ c`, `b ≠ d`) among the vertices `< n`, and
no common neighbour of `0` and `1`. -/
def girthB (n : Nat) (E : List (Nat × Nat)) : Bool :=
  allLt (fun a => allLt (fun b => !adjN E a b || allLt (fun c =>
    !(adjN E b c && adjN E c a)) n) n) n &&
  allLt (fun a => allLt (fun c => Nat.beq a c || allLt (fun b => !(adjN E a b && adjN E b c) ||
    allLt (fun d => Nat.beq b d || !(adjN E c d && adjN E d a)) n) n) n) n &&
  allLt (fun b => !(adjN E 0 b && adjN E 1 b)) n

end Bkkp.Pl
