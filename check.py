#!/usr/bin/env python3
"""Stand-alone exact check of the witnesses (Python 3.8+, standard library only).

    python check.py                       # checks witnesses/W12.json and witnesses/W16.json
    python check.py witnesses/W24.json    # any witness file(s)

For a witness file W.json this script checks, with exact integer/Fraction
arithmetic and nothing taken on trust:

  1. the graph is simple (no loops, no repeated edges in either orientation);
  2. it is triangle-free (no edge uv with a common neighbour of u and v);
  3. it is planar: W.embedding.json gives a rotation system (a cyclic order
     of the neighbours at every vertex).  We check that every rotation is a
     permutation of the neighbourhood, trace the faces, and check Euler's
     formula V - E + F = 2 on every connected component.  A rotation system
     satisfying Euler's formula is an embedding in the sphere, so the graph
     is planar.  (Where the rotation came from does not matter.)
  4. M = max { y(F) : F a vertex set inducing a forest }, by brute force over
     all 2^n vertex subsets (n <= MAX_BRUTE), each tested for acyclicity with
     a union-find over its induced edges;
  5. the ratio y(V) / M.  By weak LP duality (see README), va_f(G) >= y(V)/M
     for ANY nonnegative weights y, so ratio > 8/5 refutes BKKP Conj. 1.2;
  6. if W.cover.json exists: every listed set induces a forest, every x_F is
     >= 0 and every vertex is covered with total weight >= 1, so
     va_f(G) <= sum x_F.  If sum x_F equals the ratio, va_f is determined.

It also reports whether the graph is bipartite and a(G), the largest size of
an induced forest (from the same brute force), and checks the file's SHA-256
against witnesses/SHA256SUMS when the file is listed there.

Exit status 0 iff every witness given passes steps 1-5 (a witness too large
for the brute force fails; its lower bound is checked by verifier-a/ and
verifier-b/, and its other properties are still printed).
"""
import hashlib
import json
import os
import re
import sys
from fractions import Fraction
from math import gcd

BOUND = Fraction(8, 5)
MAX_BRUTE = 22  # 2^22 subsets is about a minute or two in CPython
HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT = [os.path.join(HERE, "witnesses", w) for w in ("W12.json", "W16.json")]
RATIONAL = re.compile(r"^(0|[1-9][0-9]*)(/([1-9][0-9]*))?$")


class Invalid(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Invalid(msg)


def rational(s):
    require(isinstance(s, str), f"weight {s!r} is not a string")
    m = RATIONAL.match(s)
    require(m is not None, f"weight {s!r} is not of the form p or p/q")
    return Fraction(int(m.group(1)), int(m.group(3) or 1))


def find(parent, x):
    while parent[x] != x:
        parent[x] = parent[parent[x]]
        x = parent[x]
    return x


def induces_forest(vertices, edges):
    """True iff the vertex set induces an acyclic graph (union-find)."""
    parent = {v: v for v in vertices}
    for u, v in edges:
        if u in parent and v in parent:
            a, b = find(parent, u), find(parent, v)
            if a == b:
                return False
            parent[a] = b
    return True


def components(n, adj):
    comp, out = [-1] * n, []
    for s in range(n):
        if comp[s] < 0:
            comp[s], stack, verts = len(out), [s], [s]
            while stack:
                for w in adj[stack.pop()]:
                    if comp[w] < 0:
                        comp[w] = len(out)
                        stack.append(w)
                        verts.append(w)
            out.append(verts)
    return comp, out


def check_planar(n, edges, adj, rotation_file):
    require(os.path.exists(rotation_file), f"no rotation system file {os.path.basename(rotation_file)}")
    with open(rotation_file, encoding="utf-8") as f:
        rot = json.load(f)["rotation"]
    require(isinstance(rot, list) and len(rot) == n, "rotation system must list n vertices")
    for v in range(n):
        require(isinstance(rot[v], list) and all(type(u) is int for u in rot[v]), f"bad rotation at {v}")
        require(len(rot[v]) == len(set(rot[v])) and set(rot[v]) == adj[v],
                f"rotation at vertex {v} is not a cyclic order of its neighbours")
    pos = [{u: i for i, u in enumerate(rot[v])} for v in range(n)]
    # face tracing: the dart (u, v) is followed by (v, w), w the successor of u around v
    seen, faces = set(), []
    for u, v in edges:
        for dart in ((u, v), (v, u)):
            if dart in seen:
                continue
            face, d = [], dart
            while d not in seen:
                seen.add(d)
                face.append(d[0])
                a, b = d
                d = (b, rot[b][(pos[b][a] + 1) % len(rot[b])])
            require(d == dart, "face tracing did not close up")
            faces.append(face)
    comp, comps = components(n, adj)
    for c, verts in enumerate(comps):
        V = len(verts)
        E = sum(1 for u, v in edges if comp[u] == c)
        F = sum(1 for face in faces if comp[face[0]] == c) if E else 1
        require(V - E + F == 2, f"Euler fails on a component: V - E + F = {V - E + F}")
    return faces, len(comps)


def bipartite(n, adj):
    col = [-1] * n
    for s in range(n):
        if col[s] < 0:
            col[s], stack = 0, [s]
            while stack:
                v = stack.pop()
                for w in adj[v]:
                    if col[w] < 0:
                        col[w] = 1 - col[v]
                        stack.append(w)
                    elif col[w] == col[v]:
                        return False
    return True


def brute_force(n, edges, w):
    """Max weight and max size over all induced forests, over all 2^n subsets."""
    emasks = [((1 << u) | (1 << v), u, v) for u, v in edges]
    best_w, best_set, best_size = -1, 0, -1
    for S in range(1 << n):
        parent = list(range(n))
        ok = True
        for em, u, v in emasks:
            if S & em == em:
                a, b = find(parent, u), find(parent, v)
                if a == b:
                    ok = False
                    break
                parent[a] = b
        if not ok:
            continue
        wt = sum(w[v] for v in range(n) if S >> v & 1)
        if wt > best_w:
            best_w, best_set = wt, S
        size = bin(S).count("1")
        if size > best_size:
            best_size = size
    return best_w, [v for v in range(n) if best_set >> v & 1], best_size


def check_cover(n, edges, path):
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    require(data.get("n") == n, "cover is for a different n")
    cov, total = [Fraction(0)] * n, Fraction(0)
    for item in data["cover"]:
        F, x = item["forest"], rational(item["x"])
        require(all(type(v) is int and 0 <= v < n for v in F) and len(set(F)) == len(F),
                f"bad vertex list in cover: {F}")
        require(induces_forest(set(F), edges), f"cover set {F} does not induce a forest")
        total += x
        for v in F:
            cov[v] += x
    require(all(c >= 1 for c in cov), "the cover does not cover every vertex with weight >= 1")
    return total, len(data["cover"])


def listed_sha256(path):
    sums = os.path.join(os.path.dirname(path), "SHA256SUMS")
    if not os.path.exists(sums):
        return None
    name = os.path.basename(path)
    with open(sums, encoding="utf-8") as f:
        for line in f:
            parts = line.split()
            if len(parts) == 2 and parts[1].lstrip("*") == name:
                return parts[0]
    return None


def check(path):
    raw = open(path, "rb").read()
    digest = hashlib.sha256(raw).hexdigest()
    print(f"== {os.path.relpath(path)}")
    print(f"   sha256        {digest}")
    listed = listed_sha256(path)
    if listed is not None:
        require(listed == digest, "sha256 differs from witnesses/SHA256SUMS")
        print("   sha256        matches SHA256SUMS")
    data = json.loads(raw.decode("utf-8"))
    n, E = data["n"], data["edges"]
    require(type(n) is int and n >= 1, "bad n")
    require(isinstance(E, list), "edges must be a list")
    edges, keys = [], set()
    for e in E:
        require(isinstance(e, list) and len(e) == 2 and all(type(x) is int for x in e), f"bad edge {e!r}")
        u, v = e
        require(0 <= u < n and 0 <= v < n, f"edge {e} out of range")
        require(u != v, f"loop at {u}")
        k = (min(u, v), max(u, v))
        require(k not in keys, f"repeated edge {k}")
        keys.add(k)
        edges.append((u, v))
    y = [rational(s) for s in data["weights"]]
    require(len(y) == n, "need exactly n weights")
    require(any(y), "weights are all zero")
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    print(f"   graph         n = {n}, m = {len(edges)}, simple")
    for u, v in edges:
        common = adj[u] & adj[v]
        require(not common, f"triangle on edge {u}-{v} (common neighbour {min(common or [0])})")
    print(f"   triangle-free yes (bipartite: {'yes' if bipartite(n, adj) else 'no'})")
    base = path[:-5] if path.endswith(".json") else path
    faces, ncomp = check_planar(n, edges, adj, base + ".embedding.json")
    lens = sorted({len(f) for f in faces})
    print(f"   planar        yes: rotation system, V - E + F = {n} - {len(edges)} + {len(faces)} = 2"
          f" ({ncomp} component{'s' if ncomp > 1 else ''}; face lengths {lens})")

    D = 1
    for q in y:
        D = D * q.denominator // gcd(D, q.denominator)
    w = [int(q * D) for q in y]
    total = Fraction(sum(w), D)
    ok = True
    if n <= MAX_BRUTE:
        bw, bset, a = brute_force(n, edges, w)
        M = Fraction(bw, D)
        ratio = total / M
        require(induces_forest(set(bset), edges) and Fraction(sum(w[v] for v in bset), D) == M,
                "internal error: best set re-check failed")
        print(f"   weights x {D:<4} {w}")
        print(f"   y(V)          {total}")
        print(f"   max y(F)      {M}   over all {1 << n} subsets; attained by F = {bset}")
        print(f"   ratio         {ratio} = {float(ratio):.6f}   ({'>' if ratio > BOUND else '<='} 8/5)")
        print(f"   a(G)          {a}   (largest induced forest; 5n/8 = {Fraction(5 * n, 8)})")
        ok = ratio > BOUND
    else:
        ratio = None
        print(f"   max y(F)      skipped: n = {n} > {MAX_BRUTE} is too large for 2^n brute force;"
              f" use verifier-a/ and verifier-b/")
    cover = base + ".cover.json"
    if os.path.exists(cover):
        cx, k = check_cover(n, edges, cover)
        print(f"   cover         {k} induced forests, every vertex covered >= 1, sum x = {cx}"
              f"  => va_f <= {cx}")
        if ratio is not None:
            require(cx >= ratio, "cover sum below the lower bound: impossible, so something is wrong")
            if cx == ratio:
                print(f"   va_f          = {ratio} exactly")
    if ratio is not None:
        print(f"   verdict       {'VIOLATES' if ok else 'does not violate'} BKKP Conjecture 1.2"
              f" (va_f >= {ratio} {'>' if ok else '<='} 8/5)")
    if ratio is None:
        return "skipped"
    return "ok" if ok else "fail"


def main(argv):
    paths = argv or DEFAULT
    result = {}
    for p in paths:
        try:
            result[p] = check(p)
        except (Invalid, KeyError, ValueError, OSError) as e:
            print(f"   INVALID: {e}")
            result[p] = "fail"
        print()
    failed = [os.path.basename(p) for p, r in result.items() if r == "fail"]
    skipped = [os.path.basename(p) for p, r in result.items() if r == "skipped"]
    if failed:
        print("FAILED: " + ", ".join(failed))
    if skipped:
        print("INCOMPLETE (no brute force, n too large): " + ", ".join(skipped))
    if not failed and not skipped:
        print(f"ALL OK: {len(result)} witness(es) violate BKKP Conjecture 1.2")
    return 0 if not failed and not skipped else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
