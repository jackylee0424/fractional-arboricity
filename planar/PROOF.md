# The planar supremum of va_f is at least 44/21

An explicit family of planar graphs G_j with weights y_j such that

  y_j(V) / max_F y_j(F) = (396·3^j − 18) / (189·3^j − 5) → 44/21 ≈ 2.095238,

where F ranges over vertex sets inducing forests. By weak LP duality each
ratio is a lower bound on va_f(G_j), so sup va_f over planar graphs is at
least 44/21. (These are lower bounds only; we do not determine va_f(G_j).)

Context: Bonamy–Kardoš–Kelly–Postle (arXiv:2009.12189) ask whether
va_f ≤ 5/2 − ε for planar graphs; 5/2 is the upper bound from Borodin's
acyclic 5-colouring. The best previously published lower bound was 52/25
(Naserasr–Pham–Pujol–Zhou, arXiv:2505.16808). Whether the supremum is
5/2 remains open.

The proof below is by hand. It was refereed independently (GPT-6.2 Astra:
correct) and is formalised in Lean in [`lean/`](lean/).

## 1. Composition lemma (exact gluing on an edge)

**Edge gadget.** Let H be a graph containing an edge uv. An *edge gadget
glued on uv* is a graph X with u, v ∈ V(X), uv ∈ E(X) and V(X) ∩ V(H) =
{u, v}. If H and X are planar, the union H ∪ X is planar: draw X inside a
thin lens along uv, with uv on its outer face.

**Lemma.** Let F ⊆ V(H ∪ X). Then (H ∪ X)[F] is a forest iff H[F ∩ V(H)]
and X[F ∩ V(X)] are both forests.

*Proof.* Suppose C is a cycle of (H ∪ X)[F] that is not inside either part.
Then C contains a vertex x of X − {u, v} and a vertex h of H − {u, v}.
Since X and H meet only in {u, v}, C passes through both u and v. The
segment of C through x is a u–v path P inside X. Then P together with the
edge uv is a cycle in X[F ∩ V(X)], because u, v ∈ F. ∎

**Profile.** For weights y ≥ 0 on X − {u, v}, the profile of X is
(C, U, V, Z). Each entry is the maximum of y(F ∩ (V(X) − {u, v})) over
induced forests F of X, with:

- C: u, v ∈ F;
- U: only u ∈ F;
- V: only v ∈ F;
- Z: u, v ∉ F.

By the lemma, for a graph built by gluing gadgets on edges,

  max_F y(F) = max over forests F_H of H of
  [ y(F_H) + Σ_gadgets (profile entry selected by F_H ∩ {u, v}) ].

The same holds recursively inside each gadget.

**Monotonicity.** Profiles are monotone in the sub-gadget profiles, since
all coefficients are nonnegative. So upper bounds on sub-gadget profiles
give upper bounds on the profile of the composed gadget.

## 2. The pieces

- **W:** the 10-vertex triangulation of NPPZ (their Fig. 2), with terminal
  edge uv:
  - 5-wheel w; x1..x5;
  - u ~ v, z, t, x1, x2, x5;
  - v ~ z, t, x3, x4;
  - z ~ x2, x3;
  - t ~ x4, x5.
  
  Our reconstruction reproduces NPPZ's value va_f(W1) = 52/25.
- **BIPY:** the pentagonal bipyramid. Rim 0-1-2-3-4-0, poles p, q adjacent
  to all rim vertices. Its terminal edge is the rim edge 01 (u = 0, v = 1).

## 3. The gadgets and their profiles

All weights are integers; "total" is the total weight of the gadget
without its terminals.

**W1:** W with weight 1 on each of its 8 inner vertices; total 8. Profile
(C, U, V, Z) = (2, 4, 4, 5). This follows from two NPPZ facts:

- a maximum induced forest of W has 5 vertices. Hence Z ≤ 5, and U, V ≤ 4
  (the forest already contains one terminal);
- a forest containing u and v has at most 4 vertices, so C ≤ 2.

The Lean proof re-checks this profile by enumeration in the kernel.

**Q:** BIPY with weights 5 on rim vertices 2, 3, 4 and 3 on each pole, and
a copy of W1 on each of the rim edges 12, 23, 34, 40.
- Total 15 + 6 + 32 = 53.
- Claim: profile ≤ (22, 25, 25, 29).

  *Proof.* Write the W1 profile as 4 + (−2, 0, 0, +1). Then Q's value is
  16 + own(F) + Σ over the 4 rim gadgets of offset(F), with offset −2, 0
  or +1 when 2, 1 or 0 of that edge's ends are in F. It suffices to show
  own + offsets ≤ (6, 9, 9, 13). Let R = F ∩ {2, 3, 4}.
  - **No pole in F.** Rim ∩ F is any proper subset of the 5-cycle.
    - Z: maximum 11, at R = {2,3,4}: 15 − 4.
    - U: maximum 9, at R = {2,3,4}: 15 − 6.
    - V: maximum 9, symmetric.
    - C: R ≠ {2,3,4}, so the maximum is 6, at R = {2,3}, {2,4} or {3,4}.
  - **Exactly one pole in F.** Rim ∩ F is independent in the cycle (the
    pole makes a triangle with each rim edge).
    - Z: 13, at R = {2,4}.
    - U: 9, at R = {2} or {3}.
    - V: 9.
    - C is impossible: the pole forms a triangle with u and v.
  - **Both poles in F.** At most one rim vertex is in F (two would close
    a 4-cycle through p and q).
    - Z: 13.
    - U: 9 (R = ∅).
    - V: 9.
    - C is impossible.

  The Lean proof checks every case exhaustively in the kernel. ∎

**B_0:** BIPY with weights 5, 5, 5 on rim vertices 2, 3, 4, 2 on p and 13
on q, and a copy of Q on each of the spokes q2, q3, q4, with Q's terminal
u on q.
- Total 15 + 15 + 159 = 189.
- Claim: profile ≤ (89, 90, 90, 92).

**B_{j+1}:** BIPY with weights 3, 3, 3 on rim vertices 2, 3, 4, 2 on p and
7 on q, and a copy of B_j on each spoke q2, q3, q4 (B_j's u on q).

## 4. The induction

**Claim.** B_j has total N_j and profile ≤ (s_j − 1, s_j, s_j, s_j + 2),
where

  s_0 = 90, N_0 = 189,  s_{j+1} = 3 s_j + 9,  N_{j+1} = 3 N_j + 18.

**Transform step.** Write the sub-gadget profile as s + (−1, 0, 0, +2), so
each spoke gadget contributes s plus an offset. The offset is −1 if q and
the rim vertex are both in F, 0 if exactly one is, and +2 if neither is.
It suffices to show

  own(F) + Σ_spokes offset ≤ (8, 9, 9, 11) for states (C, U, V, Z).

Let r = |F ∩ {2, 3, 4}|.

- **q ∈ F.** The spoke terms give 7 + 3r − r = 7 + 2r, plus 2 if p ∈ F.
  Rim ∩ F is independent in the rim cycle (triangles q i i+1).
  - If also p ∈ F, at most one rim vertex is in F (a 4-cycle p i q k
    otherwise).
  - Z: r ≤ 2 gives 11; with p, r ≤ 1 gives 11.
  - U (0 ∈ F): R ⊆ {2, 3} is independent, so r ≤ 1, giving 9. With p,
    r = 0, giving 9.
  - V: likewise 9.
  - C is impossible: q 0 1 is a triangle.
- **q ∉ F.** Every spoke has q out, so the terms give 3r + 2(3 − r) =
  6 + r, plus 2 if p ∈ F.
  - Z: r = 3 gives 9. With p, rim ∩ F is independent, so r ≤ 2, giving 10.
  - U: rim minus vertex 1 is a path, so r = 3 gives 9. With p, R ⊆ {2, 3}
    is independent, so r ≤ 1, giving 9.
  - V: 9.
  - C: the whole rim would be a 5-cycle, so r ≤ 2, giving 8. With p,
    p 0 1 is a triangle, so this is impossible.

So B_{j+1} ≤ 3 s_j + (8, 9, 9, 11) = (s_{j+1} − 1, s_{j+1}, s_{j+1},
s_{j+1} + 2), with total 3N_j + 18 = N_{j+1}. ∎

**Base.** For B_0, write Q's profile as 25 + (−3, 0, 0, +4). Then B_0 is
75 + own + Σ offsets. The same case split as above, with weights 5, 5, 5,
p = 2, q = 13, gives:

- q ∈ F: 13 + 2r (+2 if p): Z 17, U 15, V 15;
- q ∉ F: 12 + r (+2 if p): Z ≤ 16, U 15, V 15, C 14.

So B_0 ≤ 75 + (14, 15, 15, 17) = (89, 90, 90, 92). ∎

## 5. Conclusion

**The graphs.** Let G_j be B_j together with its terminal edge uv, with
weight 0 on u and v. G_j is planar: every gadget is drawn in a lens along
its host edge.

**The bound.** Every induced forest has weight at most
max(C, U, V, Z) ≤ s_j + 2. So

  va_f(G_j) ≥ N_j / (s_j + 2) = (396·3^j − 18) / (189·3^j − 5) → 396/189 = 44/21.

The proof uses only weak LP duality (see the main README): if G has a
fractional arborization of value k, then y(V) ≤ k · max_F y(F) for every
weighting y ≥ 0.

**Values and orders.** Every gadget is a single copy. The number of inner
vertices grows as I_{j+1} = 5 + 3 I_j, with I(Q) = 37 and I(B_0) = 116.

| j | n(G_j) | N_j/(s_j+2) | ≈ |
|---|---|---|---|
| 0 | 118 | 189/92 | 2.054348 |
| 1 | 355 | 585/281 | 2.081851 |
| 2 | 1066 | 1773/848 | 2.090802 (> 52/25) |
| 3 | 3199 | 5337/2549 | 2.093762 |
| 6 | 86386 | 1827/872 | 2.095183 |
| ∞ | — | 44/21 | 2.095238 |

**Theorem.** sup { va_f(G) : G planar } ≥ 44/21.

Formalised in [`lean/`](lean/) as `Bkkp.planarSupAtLeast_44_21` (and the
measure form `planarSupAtLeastBKKP_44_21`), with planarity of every G_j.
