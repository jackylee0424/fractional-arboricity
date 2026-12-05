"""Run verify.py on every control in expected.json and compare.

    python run_controls.py            (exit code 0 iff all controls pass)
"""

import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY = os.path.join(HERE, os.pardir, "verify.py")


def run_one(entry):
    cmd = [sys.executable, VERIFY, os.path.join(HERE, entry["file"])] + entry["args"]
    t = time.time()
    out = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t
    try:
        verdict = json.loads(out.stdout)
    except ValueError:
        verdict = {"status": "NO_JSON", "stderr": out.stderr[-500:]}
    return verdict, dt


def run_all(verbose=True):
    with open(os.path.join(HERE, "expected.json"), encoding="utf-8") as fh:
        expected = json.load(fh)
    rows = []
    ok_all = True
    for name, entry in expected.items():
        verdict, dt = run_one(entry)
        exp = entry["expected"]
        bad = [k for k, v in exp.items() if k != "source" and verdict.get(k) != v]
        ok = not bad
        ok_all &= ok
        rows.append((name, exp.get("status"), verdict.get("status"), verdict.get("ratio"),
                     exp.get("ratio", "-"), "PASS" if ok else "FAIL " + ",".join(bad), dt))
    if verbose:
        print("| control | expected | got | ratio | expected ratio | result | s |")
        print("|---|---|---|---|---|---|---|")
        for r in rows:
            print("| %s | %s | %s | %s | %s | %s | %.2f |" % r)
        print("%d/%d pass" % (sum(1 for r in rows if r[5] == "PASS"), len(rows)))
    return ok_all, rows


if __name__ == "__main__":
    ok, _ = run_all()
    sys.exit(0 if ok else 1)
