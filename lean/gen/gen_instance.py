"""Generate the certificate data of one witness for the Lean proof (untrusted; Lean
re-checks everything). Usage (needs networkx):
    python gen_instance.py <witness.json>
Prints, as Lean literals:
  * the edge list and the weights scaled to integers (common denominator D);
  * a 2-colouring (bipartite certificate for triangle-freeness);
  * integer coordinates of a straight-line plane drawing such that no three vertices are
    collinear and, for every two disjoint edges, one edge lies strictly on one side of the
    line through the other (exactly the conditions checked in Bkkp/Planar.lean);
  * a list of 4-cycles such that every vertex set of scaled weight > D contains one of them
    (exactly the condition checked in Bkkp/Instance*.lean).
"""
import json, sys, itertools, random, math
from fractions import Fraction
import networkx as nx

W = json.load(open(sys.argv[1]))
n = W["n"]; E = [tuple(e) for e in W["edges"]]
ws = [Fraction(s) for s in W["weights"]]
D = math.lcm(*(x.denominator for x in ws))
w = [int(x * D) for x in ws]
adj = [set() for _ in range(n)]
for a, b in E: adj[a].add(b); adj[b].add(a)

# --- 2-colouring
col = [None] * n
for s in range(n):
    if col[s] is None:
        col[s] = 0; st = [s]
        while st:
            u = st.pop()
            for v in adj[u]:
                if col[v] is None: col[v] = 1 - col[u]; st.append(v)
                assert col[v] != col[u], "not bipartite"

# --- cycle cover of the heavy sets
def weight(m): return sum(w[i] for i in range(n) if m >> i & 1)
def acyclic(m):
    par = list(range(n))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for a, b in E:
        if m >> a & 1 and m >> b & 1:
            ra, rb = f(a), f(b)
            if ra == rb: return False
            par[ra] = rb
    return True
heavy = [m for m in range(1 << n) if weight(m) > D]
assert all(not acyclic(m) for m in heavy), "heavy acyclic set"
maxac = max(weight(m) for m in range(1 << n) if acyclic(m))
c4 = {}
for a in range(n):
    for b, d in itertools.combinations(sorted(adj[a]), 2):
        for c in adj[b] & adj[d]:
            if c != a:
                key = frozenset((a, b, c, d))
                c4.setdefault(key, (a, b, c, d))
c4 = [(cyc, sum(1 << x for x in cyc)) for cyc in c4.values()]
todo = set(heavy); chosen = []
while todo:
    best = max(c4, key=lambda kv: sum(1 for m in todo if m & kv[1] == kv[1]))
    assert any(m & best[1] == best[1] for m in todo), "4-cycles do not suffice"
    chosen.append(best); todo = {m for m in todo if m & best[1] != best[1]}

# --- drawing
G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
ok, emb = nx.check_planarity(G); assert ok
base = nx.combinatorial_embedding_to_pos(emb)
def orient(a, b, c): return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
def good(P):
    if any(orient(P[a], P[b], P[c]) == 0 for a, b, c in itertools.combinations(range(n), 3)): return False
    def side(a, b, c, d):
        o1, o2 = orient(P[a], P[b], P[c]), orient(P[a], P[b], P[d]); return o1 * o2 > 0
    return all(side(a, b, c, d) or side(c, d, a, b)
               for (a, b), (c, d) in itertools.combinations(E, 2) if len({a, b, c, d}) == 4)
rng = random.Random(1)
for K in (10, 20, 40, 80):
    for _ in range(2000):
        P = [(K * base[v][0] + rng.randint(-2, 2), K * base[v][1] + rng.randint(-2, 2)) for v in range(n)]
        if good(P): break
    else: continue
    break
else: sys.exit("no drawing found")

lst = lambda xs: "[" + ", ".join(xs) + "]"
print(f"-- n = {n}, m = {len(E)}, D = {D}, total = {sum(w)}, max acyclic = {maxac}, heavy sets = {len(heavy)}")
print("edges :=", lst(f"({a}, {b})" for a, b in E))
print("weights :=", lst(str(x) for x in w))
print("colour :=", lst("true" if c else "false" for c in col))
print("drawing :=", lst(f"({x}, {y})" for x, y in P))
print(f"cycles ({len(chosen)}) :=", lst(lst(str(x) for x in cyc) for cyc, _ in chosen))
