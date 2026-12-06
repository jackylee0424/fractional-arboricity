#!/usr/bin/env python3
"""Exact checks of the girth-5 witness G7 (Python 3.8+, standard library only).

    python girth5/check_girth5.py

  1. SHA-256 of girth5/witnesses/G7.json and B11.json against SHA256SUMS;
  2. the girth of G7 is exactly 5 (BFS from every vertex);
  3. BOTH independent verifiers of this repository (verifier-a/, verifier-b/)
     on G7: simple, planar, triangle-free, and the same exact maximum forest
     weight M.  We require y(V)/M = 173/121.  (Their status field tests the
     8/5 threshold of Conjecture 1.2, so it reads NOT_VIOLATED; here the
     threshold is 10/7.)
  4. 173/121 > 10/7, so BKKP Conjecture 1.3 fails (weak LP duality:
     y(V)/M <= va_f(G7));
  5. with unit weights, verifier A gives a(G7) = 63 >= 0.7 * 79, so G7 does
     not contradict the Kowalik-Luzar-Skrekovski 7n/10 conjecture;
  6. girth5/lean/check_data.py: the Lean data equals the JSON files.

Exit status 0 iff every check passes.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from collections import deque
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WIT = os.path.join(HERE, "witnesses")


def girth(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    best = None
    for r in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[r] = 0
        q = deque([r])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    par[y] = x
                    q.append(y)
                elif par[x] != y:
                    c = dist[x] + dist[y] + 1
                    best = c if best is None else min(best, c)
    return best


def run_verifier(name, data):
    data = dict(data, claim="bkkp-vaf-violation")
    data.pop("note", None)
    fd, tmp = tempfile.mkstemp(suffix=".json")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(data, f)
        script = os.path.join(ROOT, "verifier-" + name, "verify.py")
        out = subprocess.run([sys.executable, script, tmp],
                             capture_output=True, text=True, check=False)
        return json.loads(out.stdout)
    finally:
        os.remove(tmp)


def main():
    problems = []
    sums = dict(reversed(line.split()) for line in
                open(os.path.join(WIT, "SHA256SUMS"), encoding="utf-8") if line.strip())
    for name in ("G7.json", "B11.json"):
        h = hashlib.sha256(open(os.path.join(WIT, name), "rb").read()).hexdigest()
        if sums.get(name) != h:
            problems.append(f"{name}: SHA-256 does not match SHA256SUMS")
    g7 = json.load(open(os.path.join(WIT, "G7.json"), encoding="utf-8"))
    n, edges = g7["n"], g7["edges"]
    g = girth(n, edges)
    print(f"G7: n = {n}, m = {len(edges)}, girth = {g}")
    if g != 5:
        problems.append(f"girth is {g}, not 5")

    target = Fraction(173, 121)
    forests = set()
    for v in ("a", "b"):
        d = run_verifier(v, g7)
        print(f"verifier-{v}: simple = {d.get('simple', True)}, planar = {d.get('planar')}, "
              f"triangle_free = {d.get('triangle_free')}, max_forest = {d.get('max_forest')}, "
              f"ratio = {d.get('ratio')}")
        if d.get("simple", True) is not True or d.get("planar") is not True \
                or d.get("triangle_free") is not True:
            problems.append(f"verifier-{v}: not simple/planar/triangle-free")
        if d.get("max_forest") is None:
            problems.append(f"verifier-{v}: no max_forest ({d.get('reasons') or d.get('reason')})")
            continue
        forests.add(Fraction(d["max_forest"]))
        if Fraction(d["ratio"]) != target:
            problems.append(f"verifier-{v}: ratio {d['ratio']} != {target}")
    if len(forests) != 1:
        problems.append(f"verifiers disagree on M: {sorted(forests)}")
    if not target > Fraction(10, 7):
        problems.append("173/121 is not > 10/7")
    print(f"173/121 = {float(target):.6f} > 10/7 = {10 / 7:.6f}: {target > Fraction(10, 7)}")

    unit = dict(g7, weights=["1"] * n)
    d = run_verifier("a", unit)
    a = Fraction(d["max_forest"]) if d.get("max_forest") else None
    print(f"unit weights: a(G7) = {a} (0.7 n = {Fraction(7 * n, 10)})")
    if a is None or a < Fraction(7 * n, 10):
        problems.append(f"a(G7) = {a} is below 7n/10")

    lean = os.path.join(HERE, "lean")
    out = subprocess.run([sys.executable, os.path.join(lean, "check_data.py"),
                          os.path.join(lean, "G5Bkkp", "Data.lean"),
                          os.path.join(WIT, "B11.json"), os.path.join(WIT, "G7.json")],
                         capture_output=True, text=True, check=False)
    print("Lean data: " + (out.stdout.strip().splitlines() or ["(no output)"])[-1])
    if out.returncode != 0 or "DATA OK" not in out.stdout:
        problems.append("Lean data check failed")

    for p in problems:
        print("FAIL " + p)
    print("ALL CHECKS PASSED" if not problems else "SOME CHECKS FAILED")
    return 0 if not problems else 1


if __name__ == "__main__":
    sys.exit(main())
