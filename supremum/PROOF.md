# The supremum of va_f over triangle-free planar graphs is 2

**Theorem.** For all integers D ≥ 1 and k ≥ 1 there is a finite bipartite planar graph
G(D,k) with

  va_f(G(D,k)) ≥ 1 / ( (D+1)/(2D+1) + D/k ).

**Corollary.**

- sup { va_f(G) : G finite bipartite planar } = 2.
- sup { va_f(G) : G finite triangle-free planar } = 2.
- So for no ε > 0 is va_f ≤ 2 − ε true for all triangle-free planar graphs. Bonamy, Kardoš,
  Kelly and Postle ([arXiv:2009.12189](https://arxiv.org/abs/2009.12189)) remark that such a
  bound "would already be interesting"; the answer is negative.
- No finite bipartite graph attains the value 2 ([Section 6](#6-no-finite-bipartite-graph-reaches-2)).

**Status.**

- Refereed by GPT-6.2 Astra: verdict "CORRECT WITH FIXES" ([`REVIEW.md`](REVIEW.md)). The fixes
  are included below.
- Formalised in Lean 4 + Mathlib ([`lean/`](lean/)), except for the parts listed in
  [Section 7](#7-what-is-formalised).

Throughout, va_f(G) is the optimum of the LP: minimise Σ_F x_F over induced forests F of G,
with x ≥ 0 and Σ_{F ∋ v} x_F ≥ 1 for every vertex v. It equals BKKP's measure-theoretic
definition (see the top-level [`README.md`](../README.md)). A set of vertices is *acyclic* if it
induces a forest.

## 1. Construction (nested twins)

Fix k ≥ 1. A **gadget of height j** on a *terminal pair* (p, q) of non-adjacent vertices is
defined by recursion on j:

- **T_0:** k new vertices, the *singles*, each adjacent to p and q.
- **T_j, j ≥ 1:** k *blocks*. Block i consists of a new *pair* (a_i, b_i), with a_i and b_i
  both adjacent to p and q, together with a new copy of T_{j−1} on the terminal pair
  (a_i, b_i).

The vertices of T_j adjacent to its terminals (the singles of T_0, or all a_i, b_i of T_j for
j ≥ 1) are its *top vertices*. Apart from its terminals, a gadget has no neighbours outside
itself.

**G(D,k)** is a *hub pair* (p, q) together with a gadget T_{D−1} on (p, q).

**Levels.** The hubs are at level 0. The pair vertices of the outermost gadget are at level 1,
those of the next gadget inside at level 2, and so on; the singles are at level D. Level h has
2k^h vertices for 0 ≤ h < D, and level D has k^D. So

  n = 2 + 2k + 2k² + … + 2k^{D−1} + k^D.

Every non-hub vertex is adjacent to the two terminals of its gadget, which lie on the previous
level, and to no other vertex on a lower level. Hence every edge joins consecutive levels and
m = 2(n − 2) = 2n − 4. Examples: G(2,2) has n = 10, m = 16; G(2,3) has 17, 30; G(3,2) has 22,
40.

**Bipartite.** Colour each vertex by the parity of its level.

**Simple.** All new vertices are distinct, and each new edge joins a new vertex to a terminal.

**Planar.** An explicit straight-line drawing, by recursion on j:

- Put the terminals of a gadget at (−1, 0) and (1, 0).
- Let Φ_i(u, v) = ( v/(8k), (4i + 2 − 2k + u)/(4k) ) for i = 0, …, k−1.
- In T_0, place single i at Φ_i(0, 0).
- In T_j with j ≥ 1, draw block i as the image under Φ_i of the drawing of the pair (a_i, b_i)
  with its copy of T_{j−1}: the pair goes to Φ_i(−1, 0) and Φ_i(1, 0), on the y-axis.

Φ_i maps the closed diamond |u| + |v| ≤ 1 onto a thin diamond around a segment of the y-axis.
The k diamonds are pairwise disjoint and lie inside the open diamond |x| + |y| < 1. All top
vertices lie on the y-axis, the terminal edges form two fans, and each inner gadget is a
shrunken copy drawn inside the 4-face p a_i q b_i. A fan edge meets a block's diamond only at
a corner, which is a top vertex of that block. An induction on j shows the drawing is a
straight-line plane drawing. This is the drawing used in the Lean proof (`famGraph_planar`),
and `check_family.py` checks it in exact arithmetic for small cases.

**Faces.** For (D, k) ≠ (1, 1), every face of G(D,k) is a 4-cycle, so G(D,k) is a
quadrangulation. Draw the root as parallel paths of length two between the hubs, one through
each top vertex of T_{D−1}, with a_i next to b_i. If there are at least two paths, consecutive
paths bound quadrilaterals. At each recursive step the inner gadget on (a_i, b_i) is drawn
inside the quadrilateral p a_i q b_i, as parallel length-two paths between a_i and b_i, and the
same argument applies there. **Exception:** G(1,1) is the path p – s – q on three vertices.
Its only face is bounded by a walk that traverses both edges twice, so it is not a
quadrangulation. The theorem does not use this paragraph, and it is not formalised.

## 2. Weights

The weight of a vertex at level h is

  y_v = 1 / ((2D+1) k^h).

The total is 2/(2D+1) + (D−1) · 2/(2D+1) + 1/(2D+1) = 1.

Equivalently, top down:

- The hubs get α/2 each, with α = 2/(2D+1). The gadget T_{D−1} gets the remaining mass
  1 − α = (2D−1)/(2D+1).
- A gadget T_j of mass μ splits it equally over its k blocks. In a block of mass μ/k, the two
  pair vertices get β_j · μ/(2k) each, with β_j = 2/(2j+1), and the inner T_{j−1} gets
  (1 − β_j) · μ/k.
- T_0 of mass μ gives μ/k to each single.

A gadget T_j whose terminals are at level h has mass (2j+1)/((2D+1)k^h), and its pair vertices
have weight 1/((2D+1)k^{h+1}) = β_j μ/(2k), so the two descriptions agree.

## 3. Proof of the theorem

**Duality.** Let M be the largest weight of an acyclic set. For any fractional cover x,

  1 = Σ_v y_v ≤ Σ_v y_v Σ_{F ∋ v} x_F = Σ_F x_F y(F) ≤ M Σ_F x_F,

so va_f(G) ≥ 1/M. In BKKP's measure form: if each vertex v gets φ(v) ⊆ (0, s) of measure 1 and
every colour α selects an acyclic set, then 1 = ∫₀ˢ y({v : α ∈ φ(v)}) dα ≤ sM. So it is enough
to prove

  M ≤ (D+1)/(2D+1) + D/k.   (★)

**Notation.** For a gadget T_j, normalise its weights so that its total mass is 1. For an
acyclic set F of the whole graph, write w_j(F) for the normalised weight of F ∩ V(T_j); the
terminals are not counted. Let

  a_j = (j+1)/(2j+1),  c_j = j/(2j+1),  ε_j = (j+1)/k.

**Claim.** For every acyclic set F of G(D,k) and every gadget T_j in it:

- **(A)** w_j(F) ≤ a_j + ε_j;
- **(C)** if both terminals p, q of the gadget are in F, then w_j(F) ≤ c_j + ε_j.

Only the restriction of F to the gadget and its terminals is used, and that restriction is
again acyclic. No local optima are glued together, so the bounds hold for every acyclic F of
the whole graph.

**Key fact.** Every top vertex of T_j is adjacent to both p and q. If p, q ∈ F, then two
distinct top vertices x, y in F would give the 4-cycle p x q y. So at most one top vertex is in
F. This holds across blocks too.

**Base, j = 0.** Each single has normalised weight 1/k.

- (A): w_0(F) ≤ 1 = a_0.
- (C): by the key fact at most one single is in F, so w_0(F) ≤ 1/k = c_0 + ε_0.

**Step (C), j ≥ 1.** Suppose p, q ∈ F, and let β = β_j.

- By the key fact, at most one block has a pair vertex in F. Charge that block its whole mass
  1/k.
- In every other block both pair vertices are absent, so by (A) for the inner gadget the block
  contributes at most (1 − β)/k · (a_{j−1} + ε_{j−1}).
- Charging this k times and adding 1/k gives w_j(F) ≤ (1 − β)(a_{j−1} + ε_{j−1}) + 1/k. This
  also covers the case with no exceptional block.
- The main term is (1 − β) a_{j−1} = (2j−1)/(2j+1) · j/(2j−1) = j/(2j+1) = c_j. The error is
  at most ε_{j−1} + 1/k = ε_j.

**Step (A), j ≥ 1.** Bound each block separately and add up. Normalise a block to mass 1 and
write a' = a_{j−1}, c' = c_{j−1}, ε' = ε_{j−1}, β = β_j. Its weight in F is at most:

- neither a_i nor b_i in F: (1 − β)(a' + ε'), by (A) for the inner gadget;
- exactly one of them in F: β/2 + (1 − β)(a' + ε'), by (A);
- both in F: β + (1 − β)(c' + ε'), by (C) for the inner gadget, whose terminals a_i, b_i are
  then both in F (whatever happens to p and q).

With β = 2/(2j+1):

- β/2 + (1 − β) a' = 1/(2j+1) + j/(2j+1) = a_j;
- β + (1 − β) c' = 2/(2j+1) + (j−1)/(2j+1) = a_j;
- the first row is smaller than the second.

So every block has normalised weight at most a_j + ε', and so does their average w_j(F). Since
ε' ≤ ε_j, (A) holds.

**Root.** Apply the claim to T_{D−1} on the hubs, with mass 1 − α = (2D−1)/(2D+1). Write
a = a_{D−1} = D/(2D−1), c = c_{D−1} = (D−1)/(2D−1) and ε = ε_{D−1} = D/k. The weight of F is
at most:

- both hubs in F: α + (1 − α)(c + ε), with main term (2 + D − 1)/(2D+1) = (D+1)/(2D+1);
- exactly one hub in F: α/2 + (1 − α)(a + ε), with main term (1 + D)/(2D+1);
- no hub in F: (1 − α)(a + ε), with main term D/(2D+1).

Each error is (1 − α)ε ≤ D/k. This proves (★), and with it the theorem. (For D = 1 the gadget
is T_0 and this is the base case directly.) ∎

**Sharper form (proved in Lean).** Tracking the errors exactly, and using that the exceptional
block in step (C) contains only one pair vertex, gives in integer weights (a vertex at level h
gets k^{D−h}, total (2D+1)k^D):

- (A) a gadget of height j has weight at most (j+1)k^{j+1} + j k^j in F;
- (C) at most j k^{j+1} + (j+1)k^j if both its terminals are in F;
- every acyclic set has weight at most (D+1)k^D + D k^{D−1}.

Hence va_f(G(D,k)) ≥ (2D+1)k / ((D+1)k + D), which is at least the bound of the theorem. With
k = D this is (2D+1)/(D+2) = 2 − 3/(D+2).

## 4. The supremum

**Upper bound for bipartite graphs.** The two colour classes are independent sets, so they are
induced forests, and weight 1 on each is a fractional cover: va_f ≤ 2.

**Lower bound.** For fixed D the bound of the theorem tends to (2D+1)/(D+1) = 2 − 1/(D+1) as
k → ∞. Given ε > 0, take D with 1/(D+1) < ε/2 and then k large. So
sup { va_f(G) : G bipartite planar } = 2.

**Concrete members** (from the sharper bound; both in Lean):

| Graph | n | va_f ≥ | ≈ |
|---|---|---|---|
| G(2,17) | 325 | 85/53 | 1.6038 (> 8/5) |
| G(3,26) | 18,982 | 182/107 | 1.7009 (> 1.7) |

## 5. Triangle-free planar graphs

Every bipartite graph is triangle-free, so the lower bound carries over. The upper bound
va_f ≤ va ≤ 2 for triangle-free planar graphs is known (A. Raspaud and W. Wang, *On the
vertex-arboricity of planar graphs*, European J. Combin. 29 (2008) 1064–1075: planar graphs
without 3-cycles have vertex-arboricity at most 2). It also has a short self-contained proof:

- A simple triangle-free planar graph with n ≥ 3 vertices has at most 2n − 4 edges (Euler's
  formula, since every face of a connected component with at least three vertices has a
  boundary walk of length at least 4). So it has a vertex of degree at most 3. Subgraphs are
  again triangle-free and planar, so the graph is 3-degenerate.
- Induction on n: delete a vertex v of degree at most 3 and split the rest into two induced
  forests. One of the two contains at most one neighbour of v. Put v there: adding a vertex
  with at most one neighbour to a forest keeps it a forest.
- So V splits into two induced forests, va ≤ 2, and therefore va_f ≤ 2.

Hence sup { va_f(G) : G triangle-free planar } = 2. In particular BKKP Conjecture 1.2
(va_f ≤ 8/5) fails, and so does every bound 2 − ε.

## 6. No finite bipartite graph reaches 2

The lower bound of Section 3 only gives va_f(G(D,k)) < 2 for the family itself. In fact every
finite bipartite graph G has va_f(G) < 2 (the referee's argument).

Let X, Y be the colour classes. If one of them is empty, G has no edges and va_f ≤ 1. Otherwise
choose a random vertex set S:

- with probability 1/2, S = X ∪ {y} for a uniformly random y ∈ Y;
- with probability 1/2, S = Y ∪ {x} for a uniformly random x ∈ X.

Every such S induces a star centred at the added vertex, plus isolated vertices, so it is
acyclic. A vertex of X lies in S with probability 1/2 + 1/(2|X|), and a vertex of Y with
probability 1/2 + 1/(2|Y|). Both are at least t = 1/2 + 1/(2m), where m = max(|X|, |Y|).
Putting x_S = P(S)/t gives a fractional cover of total weight 1/t, so

  va_f(G) ≤ 2m/(m+1) < 2.

So the supremum over bipartite planar graphs is not attained. We do not claim anything about
attainment for non-bipartite triangle-free planar graphs; the value of the supremum does not
depend on it.

## 7. What is formalised

The Lean 4 + Mathlib project in [`lean/`](lean/) (details in [`lean/README.md`](lean/README.md))
proves, with no `sorry` and no `native_decide`, using only the axioms
`[propext, Classical.choice, Quot.sound]`:

- `famGraph_lower` and `famGraph_lower_BKKP`: the sharper lower bound of Section 3, and the
  bound of the theorem, for all D, k ≥ 1, for the LP form and for BKKP's measure form of va_f;
- `famGraph_planar`: every G(D,k) has a straight-line plane drawing, for all D and k ≥ 1;
- bipartiteness of every G(D,k) (`tgraph_colorable`);
- `fracVertexArboricity_le_two`: va_f ≤ 2 for every finite 2-colourable graph (both forms);
- `exists_bipartite_planar_gt`, and `sSup_bipartitePlanarValues = 2` (also for the measure
  form): the supremum over finite bipartite planar graphs is exactly 2;
- `no_bound_below_two`: no constant c < 2 bounds va_f on finite triangle-free planar graphs.

Not formalised:

- **Fáry's theorem.** Lean's `IsPlanar` asks for a straight-line plane drawing. Fáry's theorem,
  used only informally, says this is the same as planarity for finite simple graphs; it
  justifies the definition. The lower bounds only use the trivial direction (a straight-line
  drawing is a drawing).
- **The triangle-free upper bound** of Section 5. So "sup = 2 over triangle-free planar graphs"
  is formal only on the lower side (`no_bound_below_two`).
- **Non-attainment** (Section 6).
- **The quadrangulation remark** in Section 1.

## 8. Checks

- [`check_family.py`](check_family.py) (standard library, about 10 s) builds G(D,k) exactly as
  the Lean definitions do, for 11 pairs (D, k) up to 106 vertices. It checks the straight-line
  drawing in exact rational arithmetic, the 2-colouring, the total weight, and, by brute force
  over all vertex subsets for n ≤ 22, that the largest acyclic weight is at most
  (D+1)k^D + D k^{D−1}.
- [`referee_check.py`](referee_check.py) is the referee's independent construction and exact
  optimisation, in units where the total weight is 1. Exact maxima M of the acyclic weight:

  | (D, k) | n | m | M | 1/M |
  |---|---|---|---|---|
  | (2, 2) | 10 | 16 | 7/10 | 10/7 |
  | (2, 3) | 17 | 30 | 2/3 | 3/2 |
  | (3, 2) | 22 | 40 | 19/28 | 28/19 |
  | (2, 5) | 37 | 70 | 16/25 | 25/16 |

  `check_family.py` finds the same maxima for the first three, in integer weights
  (14/20, 30/45, 38/56).
- [`compare_referee.py`](compare_referee.py) (needs networkx) checks that the two constructions
  are isomorphic, weights included, for 9 pairs (D, k) up to 53 vertices.
- In Lean, `Sanity.lean` checks the vertex and edge counts of G(2,2), G(2,3), G(3,2) by kernel
  computation, and `card_TV` proves the formula for n in general.

For these small members the bound 1/M is below 8/5; the proved bound passes 8/5 only for
larger members such as G(2,17). The point of the family is the limit, not small cases.
