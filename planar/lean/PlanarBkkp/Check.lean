/-!
# Kernel checkers (core Lean only, no Mathlib)

This file only defines Boolean functions on `Nat` data; their soundness is proved in
`PlanarBkkp/CheckSound.lean`. It imports nothing beyond Lean's prelude, so that the files that
evaluate the checks in the kernel (`decide +kernel`) stay small. Vertices are `Nat`s, a graph
is an edge list `E : List (Nat × Nat)`.

* **Planarity** (`injB`, `genB`, `sepB`; copied from `bip/lean/GwBip/Elim.lean` of the `planar-fvs-lp-gap` repository):
  integer points, pairwise distinct, no vertex on the line of an edge it is not on, every two
  disjoint edges separated by a line.
* **Cycles** (`cycOk`): a list `x :: rest` ending in `y` such that `x ~ y`, consecutive vertices
  are adjacent, and no consecutive pair is the edge `{x, y}` itself. Then `x` and `y` stay
  connected after deleting the edge `xy`, so `xy` is not a bridge and the vertex set is not a
  forest (`not_isAcyclic_of_cycOk`).
* **Pieces** (`enum1`, `enum2`): a pruned enumeration of the vertex sets `T` of a *piece*. The
  terminals (`terms`) are enumerated first; this fixes the target `tab[state of the
  terminals]`. Then the other vertices (`order`, each with the cycles that close at it) are
  enumerated with two prunings: the weight bound (`s + remaining weight + Σ max sub-tables ≤
  D`) and a closed listed cycle. At a leaf the value is `s + Σ_k tab_k[state of T on the
  terminals of sub-piece k]`.
* **Forest covers** (`forestB`, `covAt`): every vertex of a listed forest has at most one
  neighbour later in its list.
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

/-! ## Piece enumeration -/

/-- The weight of vertex `v`. -/
def wOf (W : List Nat) (v : Nat) : Nat := W.getD v 0

/-- Table lookup. -/
def tabAt (tab : List Nat) (i : Nat) : Nat := tab.getD i 0

/-- The maximum entry of a table. -/
def tabMax : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (tabMax xs)

/-- The state of the terminals `ts` under the membership test `f`: `Σ_i [f t_i] 2^i`. -/
def stB (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | t :: ts => Nat.add (if f t then 1 else 0) (Nat.mul 2 (stB f ts))

/-- A sub-piece, as seen by its host: its terminals and its profile table. -/
structure Kid where
  terms : List Nat
  tab : List Nat

/-- `Σ_k tab_k[state of the terminals of k under f]`. -/
def kidsVal (f : Nat → Bool) : List Kid → Nat
  | [] => 0
  | k :: ks => Nat.add (tabAt k.tab (stB f k.terms)) (kidsVal f ks)

/-- `Σ_k max tab_k`. -/
def kidsMax : List Kid → Nat
  | [] => 0
  | k :: ks => Nat.add (tabMax k.tab) (kidsMax ks)

/-- Some listed cycle lies in `ch`. -/
def anyCyc (ch : List Nat) : List (List Nat) → Bool
  | [] => false
  | c :: cs => subN c ch || anyCyc ch cs

/-- The weight of the vertices of an order. -/
def restW (W : List Nat) : List (Nat × List (List Nat)) → Nat
  | [] => 0
  | p :: ps => Nat.add (wOf W p.1) (restW W ps)

/-- The enumeration of the non-terminal vertices (`order`), with chosen vertices `ch` of
(non-terminal) weight `s`, against the target `D`. -/
def enum2 (W : List Nat) (ks : List Kid) (D : Nat) :
    List (Nat × List (List Nat)) → List Nat → Nat → Bool
  | [], ch, s => Nat.ble (Nat.add s (kidsVal (fun x => memN x ch) ks)) D
  | p :: rest, ch, s =>
      Nat.ble (Nat.add (Nat.add s (restW W (p :: rest))) (kidsMax ks)) D ||
      (enum2 W ks D rest ch s &&
        (anyCyc (p.1 :: ch) p.2 || enum2 W ks D rest (p.1 :: ch) (Nat.add s (wOf W p.1))))

/-- The enumeration of the terminals `ts` (all of `terms0`), then `enum2` against
`tab[state of terms0]`. -/
def enum1 (W : List Nat) (ks : List Kid) (tab : List Nat) (terms0 : List Nat)
    (order : List (Nat × List (List Nat))) : List Nat → List Nat → Bool
  | [], ch => enum2 W ks (tabAt tab (stB (fun x => memN x ch) terms0)) order ch 0
  | t :: ts, ch => enum1 W ks tab terms0 order ts ch && enum1 W ks tab terms0 order ts (t :: ch)

/-- All cycles attached to an order are valid. -/
def orderCyc (n : Nat) (E : List (Nat × Nat)) : List (Nat × List (List Nat)) → Bool
  | [] => true
  | p :: ps => allCyc n E p.2 && orderCyc n E ps

/-! ## Forest covers -/

/-- The number of neighbours of `u` in a list. -/
def cntNb (E : List (Nat × Nat)) (u : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add (if adjN E u x then 1 else 0) (cntNb E u xs)

/-- Every vertex has at most one neighbour later in the list. -/
def forestB (E : List (Nat × Nat)) : List Nat → Bool
  | [] => true
  | u :: us => Nat.ble (cntNb E u us) 1 && forestB E us

/-- The total weight of the listed forests containing `v`. -/
def covAt (L : List (List Nat × Nat)) (v : Nat) : Nat :=
  match L with
  | [] => 0
  | p :: ps => Nat.add (if memN v p.1 then p.2 else 0) (covAt ps v)

/-- All listed forests are valid (vertices `< n`, no repetition, the forest order). -/
def forestsOk (n : Nat) (E : List (Nat × Nat)) : List (List Nat × Nat) → Bool
  | [] => true
  | p :: ps => allBelow n p.1 && nodupN p.1 && forestB E p.1 && forestsOk n E ps

/-- `f 0 + f 1 + ⋯ + f (n-1)`. -/
def sumLt (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (f n) (sumLt f n)

end Bkkp.Pl
