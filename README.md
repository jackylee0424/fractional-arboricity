# All three Bonamy–Kardoš–Kelly–Postle fractional-arboricity conjectures are false

M. Bonamy, F. Kardoš, T. Kelly and L. Postle, *Fractional vertex-arboricity of planar graphs*,
[arXiv:2009.12189](https://arxiv.org/abs/2009.12189) (v1, 25 Sep 2020), state three
conjectures. **All three are false.** Each refutation here has an explicit graph with weights,
two independent exact verifiers, and a Lean 4 proof that uses only the standard axioms.

| Conjecture | Claimed bound | Counterexample | Section |
|---|---|---|---|
| **1.1** planar graphs | va_f ≤ 2 | 25 vertices, va_f = 27/13. First refuted by Naserasr–Pham–Pujol–Zhou (34 vertices, 52/25). We also show the planar supremum is ≥ 44/21. | [Planar graphs](#planar-graphs-conjecture-11-and-the-52--ε-question) |
| **1.2** triangle-free planar graphs | va_f ≤ 8/5 | W12, 12 vertices, va_f = 37/23 (minimum order). The triangle-free supremum is exactly 2. | [W12](#the-witness-w12), [supremum](#going-further-the-supremum-is-2) |
| **1.3** planar graphs of girth ≥ 5 | va_f ≤ 10/7 | G7, 79 vertices, va_f ≥ 173/121. The girth-5 supremum is ≥ 13/9. | [Girth five](#girth-five-conjecture-13-is-false) |

The rest of this page begins with Conjecture 1.2, the first one refuted here.

**Conjecture 1.2:**

> "Every triangle-free planar graph has fractional vertex-arboricity at most 8/5."

**It is false.** The 12-vertex bipartite planar quadrangulation W12 below has fractional
vertex-arboricity exactly **37/23 ≈ 1.6087 > 8/5**. We also find that no triangle-free planar
graph with at most 11 vertices is a counterexample, so 12 is the minimum order. That claim
carries one caveat; see [Minimality](#minimality). Going further, no bound 2 − ε holds: the
supremum of va_f over triangle-free planar graphs is 2; see
[Going further: the supremum is 2](#going-further-the-supremum-is-2).

The fractional vertex-arboricity va_f(G) is the least k such that G has a fractional
k-arborization. In BKKP's form, each vertex v gets a measurable set φ(v) ⊆ (0, k) of measure 1,
and for every α the vertices v with α ∈ φ(v) induce a forest. Equivalently, it is the optimum
of the LP: minimise Σ_F x_F over induced forests F, with x ≥ 0 and Σ_{F ∋ v} x_F ≥ 1 for every
vertex v. For the cube Q₃, va_f = 8/5, so the conjectured bound was tight.

## The witness W12

Vertices 0 … 11; 20 edges:

```
0-2  1-2  0-3  1-3  0-4  1-4  0-5  1-5  4-6  5-6
4-7  5-7  6-8  7-8  6-9  7-9  6-10 7-10 9-11 10-11
```

The vertices 0 and 1 have common neighbours {2, 3, 4, 5}; 6 and 7 have common neighbours
{4, 5, 8, 9, 10}; 9 and 10 have common neighbours {6, 7, 11}. All 10 faces are 4-cycles. The
graph is bipartite, with parts {0, 1, 6, 7, 11} and {2, 3, 4, 5, 8, 9, 10}.

Vertex weights y, in units of 1/23 (vertex 0 first):

```
y × 23 = [4, 4, 2, 2, 4, 4, 5, 5, 2, 2, 2, 1]        total 37
```

**Proof sketch.**
1. Every vertex set inducing a forest has weight at most 23/23 = 1 (finite check over all
   2¹² subsets; for example {0, 1, 4, 6, 8, 9, 10} attains 1), while y(V) = 37/23.
2. Weak duality: for any fractional k-arborization, y(V) = ∫₀ᵏ y({v : α ∈ φ(v)}) dα ≤ k · 1
   (LP form: y(V) ≤ Σ_v y_v Σ_{F∋v} x_F = Σ_F x_F y(F) ≤ Σ_F x_F). So
   va_f(W12) ≥ 37/23 > 8/5, since 37 · 5 = 185 > 184 = 8 · 23.

The bound is attained: [`witnesses/W12.cover.json`](witnesses/W12.cover.json) gives 12
induced forests with weights summing to 37/23 that cover every vertex, so va_f(W12) = 37/23.

## Check it yourself

Python 3.8 or newer, standard library only, under a second:

```sh
python check.py
```

For W12 and W16 it checks simplicity and triangle-freeness, and planarity by tracing the faces
of the rotation system in `witnesses/*.embedding.json` and checking V − E + F = 2. It finds
max y(F) by brute force over all 2ⁿ vertex subsets in exact arithmetic, and checks the cover.
Abridged output:

```
== witnesses/W12.json
   sha256        e8265152f3eb1e753cbe91944122b122f51bd8af3bb586174fa6205118e91432
   graph         n = 12, m = 20, simple
   triangle-free yes (bipartite: yes)
   planar        yes: rotation system, V - E + F = 12 - 20 + 10 = 2 (1 component; face lengths [4])
   weights x 23   [4, 4, 2, 2, 4, 4, 5, 5, 2, 2, 2, 1]
   y(V)          37/23
   max y(F)      1   over all 4096 subsets; attained by F = [0, 1, 4, 6, 8, 9, 10]
   ratio         37/23 = 1.608696   (> 8/5)
   a(G)          9   (largest induced forest; 5n/8 = 15/2)
   cover         12 induced forests, every vertex covered >= 1, sum x = 37/23  => va_f <= 37/23
   va_f          = 37/23 exactly
   verdict       VIOLATES BKKP Conjecture 1.2 (va_f >= 37/23 > 8/5)
...
ALL OK: 2 witness(es) violate BKKP Conjecture 1.2
```

`sha256sum -c SHA256SUMS` in `witnesses/` checks the files.

## How it was verified

| Check | Method | Result |
|---|---|---|
| [`check.py`](check.py) | brute force over all 2ⁿ subsets; rotation system + Euler; cover check | W12: 37/23; W16: 18/11 |
| [`verifier-a/`](verifier-a/) (Claude Opus 5.5) | planarity by Demoucron–Malgrange–Pertuiset, certified by a rotation system or a Kuratowski subgraph; max-weight induced forest by a tree-decomposition DP *and* branch and bound, which must agree | all four witnesses VIOLATED, ratios as in the table |
| [`verifier-b/`](verifier-b/) (GPT-6.2 Astra, via Codex CLI) | its own Demoucron planarity test with Euler check and Kuratowski extraction; max-weight induced forest by a frontier DP over a path decomposition | identical exact ratios |
| [`lean/`](lean/) (Lean 4 + Mathlib) | full formal proof, below | ¬ Conjecture 1.2 |

- **Blind.** The two verifiers were written blind to each other and to the search code, by
  different model families, from the frozen specification [`SPEC.md`](SPEC.md). Both pass their
  controls: the cube (8/5), the dodecahedron (10/7), K₄ and K₃,₃ (INVALID), a tree (1), C₅
  (5/4), K₅ (INVALID despite ratio 5/2), and others. Both are standard-library Python.
- **Replay a verifier** (each prints one JSON verdict):

  ```sh
  python verifier-a/verify.py witnesses/W12.json
  python verifier-b/verify.py witnesses/W12.json
  python verifier-a/controls/run_controls.py           # 35/35 controls
  cd verifier-b && python run_controls.py              # 8 controls
  ```

- **Lean** (`lean/`, Lean 4 v4.29.1, Mathlib v4.29.1):
  - `Bkkp.bkkp_conjecture_false : ¬ BKKPConjecture`, with va_f in LP form;
  - `Bkkp.bkkp_conjecture_bkkp_false`: the same for BKKP's measure-theoretic definition;
  - `Bkkp.W12.fracVertexArboricity_eq : fracVertexArboricity W12.G = 37/23`;
  - `Bkkp.W16.le_fracVertexArboricity : 18/11 ≤ fracVertexArboricity W16.G`.

  Each depends only on the axioms `[propext, Classical.choice, Quot.sound]`; there is no
  `sorry` and no `native_decide`. Triangle-free is Mathlib's `CliqueFree 3`. Planarity is
  stated as the existence of a straight-line plane drawing; W12's has explicit integer
  coordinates, checked by the kernel. By Fáry's theorem this is equivalent to planarity for
  finite simple graphs. Definitions and modelling choices: [`lean/README.md`](lean/README.md).
  To build:

  ```sh
  cd lean && lake exe cache get && lake build    # about 40 s once Mathlib is downloaded
  ```

## Minimality

**No triangle-free planar graph with n ≤ 11 vertices has va_f > 8/5.**

- A smallest counterexample has minimum degree ≥ 2 and can be made edge-maximal, so it is
  enough to treat the 2,434 connected edge-maximal triangle-free planar graphs with minimum
  degree ≥ 2 and n ≤ 11.
- For each of them, [`minimality/results/`](minimality/results/) stores an exact fractional
  cover by induced forests of total weight ≤ 8/5.
- `minimality/check_mincert.py` re-checks every cover independently, in exact arithmetic.

**Caveat:** the completeness of the graph enumeration rests on a single implementation. Its
counts match the known values for n ≤ 6, but no second enumeration has been compared with it
for 7 ≤ n ≤ 11. This claim is not formalised in Lean. Details:
[`minimality/README.md`](minimality/README.md).

## Other witnesses

All four are bipartite planar quadrangulations. `check.py` checks each for simplicity,
triangle-freeness, planarity and its cover. The lower bounds for W24 and W30 (n > 22) come from
the two verifiers, since brute force over 2ⁿ subsets is too slow there.

| Witness | n | m | va_f | ≈ | Certified by | Lean | sha256 (first 16) |
|---|---|---|---|---|---|---|---|
| [`W12`](witnesses/W12.json) | 12 | 20 | = 37/23 | 1.6087 | A, B, `check.py`, cover | `= 37/23` | `e8265152f3eb1e75` |
| [`W16`](witnesses/W16.json) | 16 | 28 | ≥ 18/11 | 1.6364 | A, B, `check.py` | `≥ 18/11` | `d73823c34322a556` |
| [`W24`](witnesses/W24.json) | 24 | 44 | = 382/229 | 1.6681 | A, B; cover via `check.py` | — | `91a1102e98392edd` |
| [`W30`](witnesses/W30.json) | 30 | 56 | = 32/19 | 1.6842 | A, B; cover via `check.py` | — | `994eaed7657637cb` |

W24 already exceeds 5/3. For W16 only the lower bound is certified here (no cover file).

## Going further: the supremum is 2

BKKP remark that even a bound va_f ≤ 2 − ε for triangle-free planar graphs, for some ε > 0,
"would already be interesting". The answer is negative.

**Theorem.** For all integers D, k ≥ 1 there is a bipartite planar graph G(D,k) with

  va_f(G(D,k)) ≥ 1 / ( (D+1)/(2D+1) + D/k ).

So sup va_f = 2 over bipartite planar graphs, and over triangle-free planar graphs.

- **Construction.** Two hubs p, q are joined through k new pairs (a, b), each of a, b adjacent
  to both hubs. Each new pair gets the same structure inside it, recursively; at the last step
  a pair is joined through k single vertices instead, which lie at depth D. G(D,k) has
  2 + 2k + … + 2k^{D−1} + k^D vertices. A vertex at depth h gets weight 1/((2D+1)k^h), and an
  induction shows that every induced forest has weight at most (D+1)/(2D+1) + D/k. For fixed
  D the bound tends to 2 − 1/(D+1) as k → ∞.
- **Upper side.** Bipartite graphs have va_f ≤ 2 (the two colour classes), and no finite
  bipartite graph reaches 2. Triangle-free planar graphs are 3-degenerate, so they split into
  two induced forests and have va ≤ 2 (also Raspaud–Wang).
- **Examples.** The bound passes 8/5 only for fairly large members: G(2,17) (n = 325) has
  va_f ≥ 85/53 ≈ 1.604, and G(3,26) (n = 18,982) has va_f ≥ 182/107 ≈ 1.701. W12 remains the
  smallest counterexample to Conjecture 1.2; the family is about the limit.
- **Proof:** [`supremum/PROOF.md`](supremum/PROOF.md).
- **Referee:** GPT-6.2 Astra, verdict "CORRECT WITH FIXES"
  ([`supremum/REVIEW.md`](supremum/REVIEW.md)). The fixes are incorporated in `PROOF.md`.
- **Lean** ([`supremum/lean/`](supremum/lean/), same toolchain and definitions as `lean/`):
  - `Bkkp.Sup.famGraph_lower`: the lower bound for all D, k ≥ 1 (and `famGraph_lower_BKKP`
    for the measure form);
  - `Bkkp.Sup.famGraph_planar`: every G(D,k) has a straight-line plane drawing;
  - `Bkkp.Sup.sSup_bipartitePlanarValues : sSup bipartitePlanarValues = 2`, and the same for
    the measure form;
  - `Bkkp.Sup.no_bound_below_two`: no c < 2 bounds va_f on triangle-free planar graphs.

  Each depends only on `[propext, Classical.choice, Quot.sound]`. Not formalised: the
  triangle-free upper bound va_f ≤ 2 and non-attainment. As for `lean/`, Fáry's theorem is
  used only informally, to justify the definition of planarity. To check and build:

  ```sh
  python supremum/check_family.py                         # exact checks of small G(D,k), ~10 s
  cd supremum/lean && lake exe cache get && lake build    # about 40 s, about 7 GB RAM
  ```

## Planar graphs: Conjecture 1.1 and the 5/2 − ε question

Conjecture 1.1 of the same paper says every planar graph has va_f ≤ 2. Naserasr, Pham, Pujol
and Zhou (NPPZ, [arXiv:2505.16808](https://arxiv.org/abs/2505.16808)) refuted it with a
34-vertex graph of va_f = 52/25. BKKP also ask whether va_f ≤ 5/2 − ε for planar graphs, for
some ε > 0; 5/2 is the upper bound from Borodin's acyclic 5-colouring. We give a smaller
counterexample, larger values, and a better lower bound on the supremum. All of it is proved in
Lean.

| Witness | n | m | va_f | ≈ | Construction |
|---|---|---|---|---|---|
| [`vaf-gt2-n25`](planar/witnesses/vaf-gt2-n25.json) | 25 | 68 | = 27/13 | 2.0769 | an edge uv with NPPZ's gadget W and a reconstructed Albertson–Berman gadget glued on it |
| [`rec-n35`](planar/witnesses/rec-n35.json) | 35 | 96 | = 25/12 | 2.0833 | an 11-vertex triangulation with W on 3 edges |
| [`rec-n47`](planar/witnesses/rec-n47.json) | 47 | 130 | = 71/34 | 2.0882 | the pentagonal bipyramid with W on each of its 5 rim edges |
| [`rec-n59`](planar/witnesses/rec-n59.json) | 59 | 165 | = 94/45 | 2.0889 | the 11-vertex triangulation with W on 6 edges |

- **Conjecture 1.1 fails at 25 vertices.** The previous smallest counterexamples were
  NPPZ's 34-vertex graph (52/25) and the 29-vertex Albertson–Berman graph of Cames van
  Batenburg, Goedgebeur and Jooken ([arXiv:2608.23260](https://arxiv.org/abs/2608.23260);
  uniform weights, 29/14). The 25-vertex graph needs non-uniform weights: its largest induced
  forest has 13 vertices, so n/a = 25/13 < 2, consistent with their result that
  Albertson–Berman counterexamples need at least 29 vertices.
- **Records.** The three larger graphs all exceed NPPZ's 52/25, which was the best value we
  found in print.
- **The supremum is at least 44/21 ≈ 2.0952.** An explicit chain of bipyramids with gadgets
  glued on edges gives planar graphs G_j with va_f(G_j) ≥ (396·3^j − 18)/(189·3^j − 5), which
  tends to 44/21. For example, G_1 (355 vertices) has va_f ≥ 585/281 ≈ 2.0819, and G_2 (1066
  vertices) has va_f ≥ 1773/848 ≈ 2.0908.
  - Proof: [`planar/PROOF.md`](planar/PROOF.md), by hand. It was refereed independently
    (GPT-6.2 Astra: correct).
  - Whether the supremum is 5/2 remains open.
- **Checks.** `python planar/check_planar.py` (about 10 s) runs both verifiers on every witness
  and compares the Lean data with the JSON files. The verifiers were written for Conjecture
  1.2, so they flag these graphs INVALID for containing triangles. They still compute
  planarity and the exact maximum forest weight, and they agree on all four witnesses.
- **Lean** ([`planar/lean/`](planar/lean/), same toolchain and definitions as `lean/`):
  - `Bkkp.bkkp_conjecture11_false`: Conjecture 1.1 is false, in the LP form (also in the
    measure form and with the attained-value form);
  - `Bkkp.planar_n25`, `planar_record_n35`, `planar_record_n47`, `planar_record_n59`: each graph
    is planar, and its va_f equals the value in the table (lower bound by weights, upper bound
    by an explicit forest cover);
  - `Bkkp.planar_family j`: G_j is planar with the lower bound above, for every j;
  - `Bkkp.planarSupAtLeast_44_21`: for every ε > 0 some planar graph has va_f > 44/21 − ε.

  Each depends only on `[propext, Classical.choice, Quot.sound]`. To build: `cd planar/lean &&
  lake exe cache get && lake build` (about 3 minutes with 8 threads, about 13 GB RAM; it needs
  `ulimit -s unlimited`).
- **Novelty:** a literature check on 2026-12-06 found no planar graph with va_f above 52/25, no
  lower bound on the supremum above 52/25, and no counterexample to Conjecture 1.1 with fewer
  than 29 vertices. Please tell us if we missed one.

## Girth five: Conjecture 1.3 is false

BKKP's Conjecture 1.3:

> "Every planar graph of girth at least five has fractional vertex-arboricity at most 10/7."

The dodecahedron attains 10/7, and BKKP prove va_f ≤ 2 − 1/324 for this class (their Theorem
1.4). **The conjecture is false.** The 79-vertex planar graph G7 of girth 5 has
**va_f(G7) ≥ 173/121 ≈ 1.42975 > 10/7 ≈ 1.42857** (173 · 7 = 1211 > 1210 = 10 · 121).

- **Construction.** B11 is a 13-vertex planar block of girth 5 with two non-adjacent
  terminals p, q: an 11-vertex inner part plus the two terminals. G7 is seven copies of B11
  glued at p and q, which become two hubs of degree 14. The weights, over a common denominator
  of 1211, are:
  - 91 on each hub;
  - 14 on the four inner vertices of each copy adjacent to a hub;
  - 13 on the other seven inner vertices.
- **Why it works.** An induced forest restricts to a forest in each copy. If it contains both
  hubs, at most one copy can join them; two would close a cycle. An exhaustive check of B11's
  2^13 subsets bounds each copy's share in every hub state. Summing gives
  max_F y(F) = 847/1211 = 121/173.
- **The family.** k copies give va_f ≥ (26k − 9)/(18k − 5). This exceeds 10/7 exactly when
  k ≥ 7, and tends to 13/9 ≈ 1.444. So the supremum over planar graphs of girth ≥ 5 is at least
  13/9.
- **The integral version holds here.** Kowalik, Lužar and Škrekovski conjecture that a planar
  graph of girth ≥ 5 has an induced forest on at least 7n/10 vertices. G7 does not contradict
  this: a(G7) = 63 ≥ 55.3. The counterexample needs non-uniform weights, so the fractional
  generalisation fails while the integral conjecture is untouched.
- **Checks.** `python girth5/check_girth5.py` (a few seconds) does the following:
  - checks the hashes;
  - computes the girth exactly (5);
  - runs both verifiers, which agree that G7 is planar and triangle-free with maximum forest
    weight 121/173;
  - checks a(G7) = 63;
  - compares the Lean data with the JSON files.

  Verifier B needed a new vertex ordering for graphs with small separators like this one; see
  `verifier-b/LOG.md`, 2026-12-06. Its earlier verdicts are unchanged.
- **Lean** ([`girth5/lean/`](girth5/lean/), same definitions as `lean/`):
  - `Bkkp.bkkp_conjecture13_false : ¬ BKKPConjecture13`, also in the measure form, the
    attained form, and with Mathlib's `girth` in place of `egirth`. Girth ≥ 5 is
    `5 ≤ G.egirth`, which is proved equivalent to "every cycle has length ≥ 5";
  - `Bkkp.Gk_spec k`: for every k ≥ 3, G_k is planar, has girth ≥ 5, and has
    va_f ≥ (26k − 9)/(18k − 5);
  - `Bkkp.exists_planar_girth5_gt`: every c < 13/9 is exceeded by some planar graph of girth
    ≥ 5.

  Each depends only on `[propext, Classical.choice, Quot.sound]`. Only lower bounds are
  formalised; the exact value va_f(G7) = 173/121, from an exact LP, is not. To build:
  `cd girth5/lean && lake exe cache get && lake build` (about 4 minutes with 8 threads, about
  20 GB RAM; it needs `ulimit -s unlimited`).
- **Novelty:** a literature check on 2026-12-06 found no planar graph of girth 5 with
  va_f > 10/7, and no lower bound on the supremum above 10/7. Please tell us if we missed one.

## What this does not refute

- **Akiyama–Watanabe** (every bipartite planar graph has an induced forest on at least 5n/8
  vertices) is *not* refuted. W12's largest induced forest has a(W12) = 9 ≥ 7.5 = 5·12/8
  vertices, and W16 has a = 12 ≥ 10 (both by brute force in `check.py`; not in Lean). The
  counterexample needs non-uniform weights: uniform weights only give n/a(W12) = 4/3.
- **Kowalik–Lužar–Škrekovski** (planar graphs of girth ≥ 5 have an induced forest on at least
  7n/10 vertices) is *not* refuted. G7 has a(G7) = 63 ≥ 55.3; see
  [Girth five](#girth-five-conjecture-13-is-false).
- **Conjecture 1.1** (planar graphs have va_f ≤ 2) was first refuted by Naserasr, Pham,
  Pujol and Zhou, [arXiv:2505.16808](https://arxiv.org/abs/2505.16808), with va_f = 52/25.
  Their graphs, and ours in [Planar graphs](#planar-graphs-conjecture-11-and-the-52--ε-question),
  contain triangles, so they do not bear on Conjecture 1.2.

## Credits

- Marthe Bonamy, František Kardoš, Tom Kelly and Luke Postle posed the conjectures
  (arXiv:2009.12189), and named the cube as a tight example for 8/5.
- Naserasr, Pham, Pujol and Zhou refuted Conjecture 1.1 (*Fractional balanced chromatic number
  and arboricity of planar (signed) graphs*, arXiv:2505.16808; J. Graph Theory,
  doi:10.1002/jgt.70047).
- Raspaud and Wang proved va ≤ 2 for planar graphs without 3-cycles (*On the
  vertex-arboricity of planar graphs*, European J. Combin. 29 (2008)).
- The Lean proof is built on Mathlib.

## Provenance

The counterexample was found and verified by AI agents: Claude Opus 5.5 (Anthropic) and
GPT-6.2 Astra (OpenAI, via the Codex CLI). The repository author directed the work and checked
the results.

- **Search, Lean proof and verifier A:** Claude Opus 5.5 agents. The search used local search
  and LP column generation over nested K₂,ₖ-type constructions.
- **Verifier B:** GPT-6.2 Astra, written without seeing verifier A or the search code.
- **Supremum is 2:** construction and proof by the search lane (Claude Opus 5.5); independent
  referee report by GPT-6.2 Astra; Lean proof by Claude Opus 5.5.
- **Planar graphs:** found by a search over edge-gadget constructions (exact profile tables,
  value iteration; Claude Opus 5.5). Certified by both verifiers; the 44/21 proof was
  refereed by GPT-6.2 Astra; Lean proof by Claude Opus 5.5.
- **Girth five:** found by a GPU enumeration of two-terminal girth-5 blocks with exact
  profile LPs (Claude Opus 5.5). Certified by both verifiers, with verifier B's ordering fix by
  GPT-6.2 Astra written without seeing the witness. Lean proof by Claude Opus 5.5.
- **Agreement:** both verifiers agree exactly on all four witnesses. The brute force in
  `check.py` agrees on W12 and W16, and so did a separate brute-force re-check by the
  coordinating agent.
- **Specification:** the statement and the acceptance criteria were frozen in `SPEC.md`
  before any search.
- **Novelty:** a literature check on 2026-12-05 found no earlier counterexample to
  Conjecture 1.2 and no lower bound above 8/5. Please tell us if we missed one.
- **Logs:** the agents' working notes are in `verifier-a/LOG.md`, `verifier-b/LOG.md`,
  `lean/LOG.md` and `supremum/lean/LOG.md`.

## Layout

```
check.py          stand-alone exact checker (stdlib only)
SPEC.md           the frozen statement and acceptance criteria the verifiers were written to
witnesses/        W12, W16, W24, W30: graph + weights (.json), rotation systems
                  (.embedding.json), LP covers (.cover.json), SHA256SUMS
verifier-a/       verifier A (Claude Opus 5.5), with controls, tests and log
verifier-b/       verifier B (GPT-6.2 Astra), with controls, tests and log
lean/             Lean 4 + Mathlib proof
minimality/       certificates that no graph with n <= 11 is a counterexample, and checkers
supremum/         the supremum is 2: PROOF.md, referee report (REVIEW.md), exact checks
                  (check_family.py, referee_check.py, compare_referee.py)
supremum/lean/    Lean 4 + Mathlib proof of the supremum result
planar/           planar graphs (Conjecture 1.1, records, sup >= 44/21): witnesses/,
                  PROOF.md, check_planar.py, lean/ (Lean 4 + Mathlib proof)
girth5/           girth five (Conjecture 1.3): witnesses/ (G7, block B11),
                  check_girth5.py, lean/ (Lean 4 + Mathlib proof)
```

Witness format (also read by both verifiers): `{"claim": "bkkp-vaf-violation", "n": …,
"edges": [[u, v], …], "weights": ["p/q", …]}`, with vertices `0 … n−1`.
