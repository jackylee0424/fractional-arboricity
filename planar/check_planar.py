#!/usr/bin/env python3
"""Exact checks of the planar witnesses (Python 3.8+, standard library only).

    python planar/check_planar.py

For each witness in planar/witnesses/ this script:

  1. checks its SHA-256 against planar/witnesses/SHA256SUMS;
  2. runs BOTH independent verifiers of this repository (verifier-a/ and
     verifier-b/, written blind to each other) on it.  Those verifiers were
     written for Conjecture 1.2 (triangle-free graphs): they report status
     INVALID because these graphs contain triangles, but they still check
     simplicity and planarity and compute the exact maximum forest weight
     M = max { y(F) : F induces a forest }.  We require from both:
     simple, planar, the same M, and y(V)/M equal to the expected value;
  3. checks y(V)/M > 2 (Conjecture 1.1 fails), and > 52/25 for the records;
  4. compares the Lean data file (planar/lean/PlanarBkkp/N<n>Data.lean):
     the SHA-256 in its header, its edge list and its weights must equal
     the JSON witness.

By weak LP duality y(V)/M <= va_f(G).  The Lean proof (planar/lean/) proves
these lower bounds and, with explicit forest covers, the exact values.

Exit status 0 iff every check passes.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WIT = os.path.join(HERE, "witnesses")
LEAN = os.path.join(HERE, "lean", "PlanarBkkp")

# witness file, Lean data module, expected y(V)/M, threshold it must beat
CASES = [
    ("vaf-gt2-n25.json", "N25Data.lean", Fraction(27, 13), Fraction(2)),
    ("rec-n35.json", "N35Data.lean", Fraction(25, 12), Fraction(52, 25)),
    ("rec-n47.json", "N47Data.lean", Fraction(71, 34), Fraction(52, 25)),
    ("rec-n59.json", "N59Data.lean", Fraction(94, 45), Fraction(52, 25)),
]


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def run_verifier(name, witness):
    """Run verifier-<name> on a copy of the witness with the claim field the
    verifiers expect; return its JSON verdict."""
    with open(witness, encoding="utf-8") as f:
        data = json.load(f)
    data["claim"] = "bkkp-vaf-violation"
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


def lean_lists(path):
    text = open(path, encoding="utf-8").read()
    sha = re.search(r"sha256 ([0-9a-f]{64})", text).group(1)
    edges = re.search(r"def edges : List \(Nat × Nat\) :=\s*\[(.*?)\]", text, re.S).group(1)
    edges = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", edges)]
    wts = re.search(r"def wts : List Nat :=\s*\[(.*?)\]", text, re.S).group(1)
    wts = [int(x) for x in wts.split(",")]
    scale = int(re.search(r"JSON weights times (\d+)", text).group(1))
    return sha, edges, wts, scale


def main():
    sums = {}
    with open(os.path.join(WIT, "SHA256SUMS"), encoding="utf-8") as f:
        for line in f:
            h, name = line.split()
            sums[name] = h
    ok = True
    for wfile, lfile, expected, threshold in CASES:
        path = os.path.join(WIT, wfile)
        problems = []
        h = sha256(path)
        if sums.get(wfile) != h:
            problems.append("SHA-256 does not match SHA256SUMS")
        with open(path, encoding="utf-8") as f:
            w = json.load(f)
        verdicts = {v: run_verifier(v, path) for v in ("a", "b")}
        forests = set()
        for v, d in verdicts.items():
            if d.get("simple", True) is not True:
                problems.append(f"verifier-{v}: not simple")
            if d.get("planar") is not True:
                problems.append(f"verifier-{v}: planar = {d.get('planar')}")
            if d.get("max_forest") is None or d.get("ratio") is None:
                problems.append(f"verifier-{v}: no max_forest/ratio ({d.get('reasons') or d.get('reason')})")
                continue
            forests.add(Fraction(d["max_forest"]))
            if Fraction(d["ratio"]) != expected:
                problems.append(f"verifier-{v}: ratio {d['ratio']} != {expected}")
        if len(forests) > 1:
            problems.append(f"verifiers disagree on M: {sorted(forests)}")
        if not expected > threshold:
            problems.append(f"{expected} is not > {threshold}")
        sha, edges, wts, scale = lean_lists(os.path.join(LEAN, lfile))
        if sha != h:
            problems.append("Lean header SHA-256 differs from the witness")
        if edges != [tuple(e) for e in w["edges"]]:
            problems.append("Lean edge list differs from the witness")
        if [Fraction(x) for x in wts] != [scale * Fraction(x) for x in w["weights"]]:
            problems.append("Lean weights differ from the witness")
        m = forests.pop() if len(forests) == 1 else None
        line = (f"{wfile}: n = {w['n']}, m = {len(w['edges'])}, y(V) = "
                f"{sum(Fraction(x) for x in w['weights'])}, M = {m}, ratio = {expected} "
                f"> {threshold}")
        if problems:
            ok = False
            print("FAIL " + line)
            for p in problems:
                print("     " + p)
        else:
            print("ok   " + line + "  [both verifiers, Lean data]")
    print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
