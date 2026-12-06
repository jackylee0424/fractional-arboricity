import hashlib
import sys
import json

import pytest

from benchmark import sample
from run_controls import EXPECTED, HERE, brute, check
from verify import verify
from fractions import Fraction


@pytest.mark.parametrize("name", EXPECTED)
def test_control(name):
    check(name)


@pytest.mark.parametrize("n", [6, 10, 16, 22])
def test_random_weighted(n):
    raw = sample(n, 4)
    verdict = verify(raw)
    assert verdict["planar"] and verdict["triangle_free"]
    assert Fraction(verdict["max_forest"]) == brute(json.loads(raw))[0]


@pytest.mark.parametrize("updates", [
    {"edges": [[0, 1], [1, 0]]}, {"edges": [[0, 0]]}, {"edges": [[0, 8]]},
    {"edges": [[False, 1]]}, {"weights": ["0"]*8}, {"weights": [1]*8},
    {"weights": ["-1"]*8}, {"weights": ["1/0"]*8}, {"weights": []},
    {"claim": "other"}, {"n": -1},
])
def test_invalid(updates):
    data = json.loads((HERE / "controls/q3.json").read_bytes())
    assert verify(json.dumps(data | updates).encode())["status"] == "INVALID"


def test_subdivided_obstruction():
    data = json.loads((HERE / "controls/k33.json").read_bytes())
    data.update(n=17, weights=["1"]*17)
    edges = [[0, 15]]  # pendant and isolated vertices
    for i, (u, v) in enumerate(data["edges"], 6):
        edges.extend([[u, i], [i, v]])
    data["edges"] = edges
    cert = verify(json.dumps(data).encode())["kuratowski"]
    assert cert["type"] == "K3,3"
    assert len(cert["paths"]) == 9
    assert all(len(path) == 3 for path in cert["paths"])


def test_disconnected_zero_weights():
    data = dict(claim="bkkp-vaf-violation", n=9, edges=[[0,1],[1,2],[2,3],[3,0],[4,5]],
                weights=["0"]*6 + ["1/7","2/11","0"])
    verdict = verify(json.dumps(data).encode())
    assert verdict["ratio"] == "1" and verdict["total"] == "25/77"
    assert len(verdict["rotation_system"]) == 9


@pytest.mark.parametrize("n", [11, 15, 20, 50, 60, 79, 80, 90])
def test_hub_blocks(n):
    from hard_controls import hubs, oracle
    data, blocks = hubs(n, 984 + n)
    verdict = verify(json.dumps(data).encode())
    assert verdict["planar"] and verdict["triangle_free"]
    value = Fraction(verdict["max_forest"])
    assert value == oracle(data, blocks)
    if n <= 20:
        assert value == brute(data)[0]


@pytest.mark.parametrize("n", [17, 20, 60, 79, 90])
def test_random_planar(n):
    from hard_controls import random_planar
    data = random_planar(n)
    verdict = verify(json.dumps(data).encode())
    assert verdict["planar"] and verdict["triangle_free"]
    if n <= 20:
        assert Fraction(verdict["max_forest"]) == brute(data)[0]


@pytest.mark.skipif(sys.platform != "linux", reason="Linux address-space cap")
def test_memory_error_verdict(tmp_path):
    import resource
    import subprocess
    path = tmp_path / "oversized.json"
    raw = b'{"claim":"bkkp-vaf-violation","n":2000000,"edges":[]}'
    path.write_bytes(raw)

    def tight_limit():
        resource.setrlimit(resource.RLIMIT_AS, (64 << 20, 64 << 20))

    result = subprocess.check_output([sys.executable, str(HERE / "verify.py"), str(path)],
                                     preexec_fn=tight_limit)
    error = json.loads(result)
    assert error["status"] == "ERROR" and "memory" in error["reason"]
    assert error["witness_sha256"] == hashlib.sha256(raw).hexdigest()
