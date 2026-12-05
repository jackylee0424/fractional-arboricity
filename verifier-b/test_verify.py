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
