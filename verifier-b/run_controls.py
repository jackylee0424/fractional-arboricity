"""Run controls, including exhaustive subset checks, without dependencies."""
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).parent
EXPECTED = json.loads((HERE / "controls/expected.json").read_text())
FIELDS = ("status", "planar", "triangle_free", "total", "max_forest", "ratio")


def brute(data):
    # Every subset appears once. Adding a vertex to a forest closes a
    # cycle iff two of its neighbors are reachable from each other.
    n = data["n"]
    if n > 22:
        raise ValueError("subset oracle limited to 22 vertices")
    adj = [0] * n
    for u, v in data["edges"]:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    weights = list(map(Fraction, data["weights"]))
    scale = math.lcm(*(w.denominator for w in weights))
    scaled = [int(w * scale) for w in weights]
    uniform = len(set(scaled)) == 1
    ok = bytearray(1 << n)
    ok[0] = 1
    best = 0
    for mask in range(1, 1 << n):
        bit = mask & -mask
        rest = mask ^ bit
        if not ok[rest]:
            continue
        contacts = adj[bit.bit_length()-1] & rest
        while contacts & (contacts-1):
            front = contacts & -contacts
            contacts ^= front
            seen = front
            while front:
                node = front & -front
                new = adj[node.bit_length()-1] & rest & ~seen
                seen |= new
                front = (front ^ node) | new
            if seen & contacts:
                break
        else:
            ok[mask] = 1
            weight = (mask.bit_count() * scaled[0] if uniform else
                      sum(w for v, w in enumerate(scaled) if mask >> v & 1))
            best = max(best, weight)
    return Fraction(best, scale), ok


def check(name):
    path = HERE / "controls" / (name + ".json")
    raw = path.read_bytes()
    data = json.loads(raw)
    verdict = json.loads(subprocess.check_output([sys.executable, str(HERE / "verify.py"), str(path)]))
    assert [verdict[k] for k in FIELDS] == EXPECTED[name], verdict
    assert verdict["witness_sha256"] == hashlib.sha256(raw).hexdigest()
    optimum, acyclic = brute(data)
    assert Fraction(verdict["max_forest"]) == optimum
    chosen = verdict["forest_attaining_max"]
    assert acyclic[sum(1 << v for v in chosen)]
    assert sum(Fraction(data["weights"][v]) for v in chosen) == optimum
    return verdict


if __name__ == "__main__":
    for name in EXPECTED:
        verdict = check(name)
        print(name, verdict["status"], verdict["ratio"])
