# Verifier B, 2026-12-05

Implemented independently inside this directory, using Python's standard library.
No other verifier or search implementation was inspected. No conjecture search,
Lean check, commit, or publication was performed.

## Verification

Planarity splits connected components at cut vertices, starts each remaining
block with a cycle, and adds paths of segments to admissible faces (Demoucron).
Cyclic neighbor lists are concatenated at cut vertices. The checker traces
every directed edge in its rotation and tests Euler's equation separately on
each component, counting one face for an isolated vertex. On rejection it
greedily removes dispensable edges, follows degree-two chains, and checks the
resulting distinct branch pairs and internally disjoint paths against K5 or
K3,3. Path entries are original vertex IDs in traversal order. The rotation
array is indexed by vertex ID, in a consistent cyclic orientation.

Forest optimization scales all weights by the LCM of their denominators.
Each component uses a path decomposition induced by a breadth-first order.
After each vertex, the DP key is the partition of retained frontier vertices
by connectivity in the induced prefix forest. Skipping a vertex preserves this
partition. Taking it is legal exactly when its retained earlier neighbors
belong to distinct blocks. It joins those blocks. Forgetting a vertex after
its last incident edge preserves all connectivity visible to later vertices.
Thus among equal keys only the greatest prefix weight can matter. The terminal
empty key gives the optimum, and a retained bitmask reconstructs an attainer.
The verifier checks its induced edge count per connected component and its
weight before returning. Runtime and memory are exponential in frontier width.
There is no cutoff or approximation. Dense nonplanar inputs can also incur many
planarity checks during certificate extraction.

## Controls and timings

The eight fixed expectations are in controls/expected.json, in the field
order specified by run_controls.FIELDS. Cube and dodecahedron uniform values
are frozen SPEC controls. A clique permits at most two vertices, K3,3 permits
at most one vertex on one side, a tree permits all vertices, and a cycle
requires omitting one. Independent enumeration checks every control, including
the perturbed cube, and seeded weighted instances through n=22. The oracle
visits all masks, testing connectivity by graph traversal. The pytest suite
passed all 25 cases on Python 3.12.3.

Measured median in-process times over seven sequential calls (milliseconds),
including parsing, hashing, certificates and optimization. Q3 0.396,
dodecahedron 2.972, K4 0.112, K3,3 0.626, tree 0.140, C5 0.120,
K5 0.637, perturbed Q3 0.336. The reproducible benchmark uses grids with
random vertical-edge deletions, a retained spanning tree, shuffled labels,
and random integer weights from 1 through 9. Seed is 20261205+n. Results
(n, m, ratio, ms) were (30,46,153/128,3.027), (40,61,201/175,5.501),
and (60,95,287/253,27.038). These are narrow grids and do not measure
worst-case performance for graphs of these orders.

## SPEC conventions requiring clarification

- Hash preimage is unspecified. We hash the original file bytes.
- Rational string grammar and canonical output spelling are unspecified.
  Input accepts signed decimal integers and fractions with unsigned positive
  denominators, subject to nonnegative value. Output uses reduced fractions
  and writes whole numbers as integer strings.
- The witness schema permits nonnegative weights, while the dual excludes
  the zero vector. All-zero weights (including empty input vectors) are INVALID.
- For malformed witnesses, fields that cannot be evaluated are null. Valid
  simple graph/weight inputs outside the graph class still receive both
  property checks, a planarity certificate and the exact forest optimum.
  Read failures and internal failures produce ERROR.
- Certificate field names and tie breaking are unspecified. Outputs use
  rotation_system or kuratowski. Any maximizing forest suffices.

## 2026-12-06 — separator ordering and memory ceiling

The forest solver now tries a recursive separator-first order on pieces larger
than 12 vertices. It enumerates vertex cuts of size one and two and minimizes
largest remaining component size plus cut size. It orders the cut first, then
each component contiguously. At each recursive call it compares that order
with the previous BFS order by maximum frontier, then total frontier size.
Only the vertex order changes. In particular a path through a finished piece
still joins its two selected hubs in the partition. Any later path completing
a cycle is rejected by the ordinary induced-forest transition. This preserves
exactness including on graphs with no useful separator. Worst-case state count
remains exponential in the selected order's frontier width.

The CLI caps process virtual address space on Linux before reading the witness.
It respects a tighter inherited limit. On Windows it installs a process-memory
job limit (implemented but untested here). The ceiling is 7,000,000,000 bytes.
Allocation failure returns a JSON ERROR. A Linux control forces failure under
64 MiB and checks both the reason and input digest. In-process callers of
verify() should set their own limit, as the benchmark does.

Ran all 39 tests sequentially under a 2,000,000,000-byte address-space ceiling
with `(ulimit -v 1953125; python3 -m pytest -q)` in 6.35 s. Existing verdict
controls pass. New seeded, randomly relabeled planar blocks consist of fused
pentagons with optional edge subdivisions, sharing only two outer-face hubs.
The independent oracle enumerates interior subsets for each hub assignment,
rejects cycles by union-find and maximizes over which single block may join
the hubs. Compared optima at 11, 15, 20, 50, 60, 79, 80 and 90 vertices with
nonuniform rational weights. Also checked full-graph brute force at the three
small sizes. A second generator starts with a random plane triangulation and
retains edges in shuffled order if no cycle of length below five is created.
Exercised it at 17, 20, 60, 79 and 90 vertices, with brute force at 17 and 20.

Fresh Linux Python process per row, same 2 GB ceiling, seed 984+n.
Run `python3 hard_controls.py N` for each row. Wall time covers verify(raw),
including certificates and the attainer check. Peak RSS covers the entire
process including interpreter startup and graph generation.

| n | edges | BFS frontier | selected frontier | wall (s) | peak RSS (KiB) |
|---:|---:|---:|---:|---:|---:|
| 40 | 54 | 8 | 4 | 0.0104 | 16960 |
| 60 | 82 | 12 | 4 | 0.0329 | 17120 |
| 80 | 110 | 16 | 4 | 0.0671 | 17120 |

The withheld graph was unavailable. These measurements apply to synthetic
inputs. All edits and inspections of verifier implementations stayed within B.
