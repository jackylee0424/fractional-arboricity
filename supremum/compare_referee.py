"""Cross-check: the graph and weights of check_family.py (which mirror the Lean definitions)
are isomorphic, weights included, to the referee's independent construction
(referee_check.py, written by the referee). Needs networkx. Usage: python compare_referee.py"""
import importlib.util
import os
import networkx as nx
from check_family import build

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    "refcheck", os.path.join(here, "referee_check.py"))
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)

for (D, k) in [(1, 1), (1, 3), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (2, 5)]:
    verts, es, pos, w, col = build(k, D - 1)
    A = nx.Graph()
    A.add_nodes_from((v, {"w": w[v]}) for v in verts)
    A.add_edges_from(es)
    weights, edges, _ = ref.build(D, k)
    B = nx.Graph()
    B.add_nodes_from((i, {"w": x}) for i, x in enumerate(weights))
    B.add_edges_from(edges)
    iso = nx.is_isomorphic(A, B, node_match=lambda a, b: a["w"] == b["w"])
    print(f"D={D} k={k}: n={A.number_of_nodes()} m={A.number_of_edges()} "
          f"weighted-isomorphic to referee's G(D,k): {iso}")
    assert iso
