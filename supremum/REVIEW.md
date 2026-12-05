# Referee report — CORRECT WITH FIXES

> Independent referee report (GPT-6.2 Astra, via the Codex CLI) on the draft of [`PROOF.md`](PROOF.md), written before the Lean proof; line numbers refer to that draft, "SPEC" is [`../SPEC.md`](../SPEC.md), and only paths were edited.

The weighted inequality holds for every integer D,k ≥ 1. Both suprema are 2, which rules out every uniform positive gap below 2 in the triangle-free planar class. The construction has one exception to its quadrangulation claim. The triangle-free upper bound and the finite nonattainment assertion also need justifications in the text.

## Construction and conclusions, by line of the draft

- **11–17.** The fixed-D limit is correct. Take the supremum over k first and then let D grow. This only uses lower bounds on the actual values.
- **18–22.** Both colour classes induce forests. Inclusion in the triangle-free planar class transfers the lower bound on the supremum. For the upper bound, my confidence in the stated Raspaud–Wang mathematical bound is high. It also follows independently from Euler's formula. Every nonempty simple triangle-free planar subgraph has a vertex of degree at most three (a forest is immediate, and a connected component of minimum degree four would have all facial walks of length at least four, giving m ≤ 2n−4). Delete such a vertex, partition the remainder into two induced forests inductively, and restore it to a part containing at most one neighbour. This proves va ≤ 2 and therefore va_f ≤ 2. I did not check the bibliographic attribution externally. SPEC identifies the numbered BKKP conjecture as the stronger 8/5 statement. The supremum refutes that statement as well as the positive-gap question.
- **24.** True, but the displayed lower bound cannot establish strict nonattainment. For bipartition X,Y, put half the probability on X plus a uniformly random vertex of Y, and half on Y plus a uniformly random vertex of X. Every sample induces a star with possible isolated vertices. The minimum inclusion probability t is strictly above 1/2. Scaling the distribution by 1/t gives a forest cover of cost below 2.
- **28–36, 41.** Draw the root as parallel length-two paths between the hubs on the sphere, with distinct intermediate vertices. At a recursive insertion the terminals are opposite corners of a designated quadrilateral. Draw the new length-two paths as parallel arcs across its disk. Consecutive paths enclose quadrilaterals, and the two boundary regions each use one new path and one old length-two boundary path. Pair consecutive paths as specified and recurse inside their disjoint face interiors. The root with exactly two paths has two available faces and needs at most one for a paired child. This argument uses the particular designated faces, without assuming insertion into any common face preserves quadrangulation.
- **37–40.** All new vertices are distinct, and each new edge joins a new vertex to a distinct terminal of the opposite colour. Each gadget interior has outside neighbours only among its two terminals, by construction. A pair vertex can have neighbours at the next level, all inside its own gadget. **Correction:** G(1,1) is the three-vertex path. Its unique facial walk traverses both edges twice and is not a 4-cycle. All other roots have at least two paths and the face argument applies, including k=1 at deeper levels. Simplicity, planarity and bipartiteness include the exception.
- **42–56.** Level h has 2k^h vertices for 0 ≤ h < D and the last level has k^D. The split telescopes: a gadget at depth h of remaining height D−1−h has mass (2D−1−2h)/((2D+1)k^h). Consequently a vertex at depth h, including either hub at depth zero or a final single at depth D, has weight 1/((2D+1)k^h). These masses sum to one. The pair split only applies at positive gadget height.

## Forest induction

- **60–71.** Interpret each gadget bound relative to its own total mass. Its terminals contribute zero to that accounting, even when selected. Restriction of the global induced forest to any gadget with its terminals preserves acyclicity.
- **73–75.** Any two distinct selected top vertices x,y force the four edges of p–x–q–y–p when both terminals are selected. This applies even across blocks. An exterior path can introduce additional obstructions, but cannot undo this cycle.
- **77–79.** A base gadget has total mass one and k singles of weight 1/k. Thus A holds even without error and C holds with precisely the stated allowance, including k=1.
- **81–86.** At most one exceptional block contains a selected pair vertex. Charging its entire mass 1/k dominates every possible selection of its descendants. All other pair vertices are absent, and unconditional A bounds their respective inner masses. Charging the latter estimate k times and adding 1/k remains an upper bound even when there is no exceptional block.
- **87–88.** The main term is j/(2j+1). The remaining error is (1−β_j)ε_{j−1}+1/k ≤ (j+1)/k.
- **90–98.** The three rows exhaust the pair's possible occupancies. In the first two, unconditional A applies. In the third, precisely these two vertices are the inner terminals and are selected, so C applies irrespective of the outer terminals. Pair weights enter exactly once. The argument bounds a restriction of an actual forest in every row. It never needs to glue local maximizers, which could indeed create cycles leaving and re-entering through terminals.
- **100–104.** The one-vertex and two-vertex main terms both equal (j+1)/(2j+1); the zero-vertex term is smaller by β_j/2 than the one-vertex term. The normalized error is at most ε_{j−1} in each row. The k equal block masses give an average and hence no factor k in the error.
- **106–114.** With two hubs use C and add 2/(2D+1); with exactly one use A and add 1/(2D+1); with neither use A alone. The resulting main numerators over 2D+1 are D+1, D+1 and D. Each error is (1−α)D/k ≤ D/k. This includes D=1 directly from the base. The reciprocal is legitimate since a singleton has positive weight.
- **116–163.** The recursion's numerical motivation and the separate table of optimal LP values play no role in the theorem. In lines 159–161 the proof gives a liminf inequality. Existence of the fixed-D limit need not be assumed. I did not audit the table.

## SPEC amendment 1 and duality

For any feasible palette of length s, each colour selects a forest of weight at most M. Integrating the finite sum of weighted measurable indicators gives exactly the total vertex weight one, hence 1 ≤ sM. Taking the infimum preserves the lower bound. In LP language, y/M is feasible for the forest-cover dual. For full equivalence, partition a palette by its finitely many membership patterns to obtain LP variables equal to their measures. Conversely allocate disjoint intervals of the prescribed LP lengths to the forests, then trim each vertex's allocation measurably to length one. Trimming preserves the forest property at each colour, and interval endpoints can be left unused. Amendment 1 needs only the integral direction.

## Independent exact computation

Run `python3 supremum/referee_check.py` from the repo root. The script constructs the explicit edges level by level and scales all weights by (2D+1)k^D. It enumerates every selection above the final level and rejects cycles using connected components. For each surviving selection all final singles with at most one selected neighbour can be added. Each other single acts as a subdivided edge between its selected neighbours. After contracting the current forest components, keep these equal-weight edges whenever they join distinct components. This produces a spanning forest of the component multigraph, hence retains the maximum possible number of such singles (including in the presence of loops or parallel edges). This optimization accounts for connections through the whole selected graph. It imports only the Python standard library.

| D | k | vertices | edges | exact M | claimed upper bound on M |
|---|---|---|---|---|---|
| 2 | 2 | 10 | 16 | 7/10 | 8/5 |
| 2 | 3 | 17 | 30 | 2/3 | 19/15 |
| 3 | 2 | 22 | 40 | 19/28 | 29/14 |
| 2 | 5 | 37 | 70 | 16/25 | 1 |

All four inequalities hold. For these parameters the proposed upper bound is at least one, so the inequality check alone follows from normalization. The exact maxima provide a more discriminating comparison for future implementations. This review is a mathematical audit with independent finite checks; the proof has no Lean verification here.
