"""Identify the exact six-fold values below 8193! from the modular scan."""
from math import factorial
import json
from pathlib import Path

report = json.loads(Path(__file__).with_name("limit8192.json").read_text())
bound = report["bound_inclusive"]
modulus = report["modulus"]
assert bound == 8192 and report["max_residue_multiplicity"] == 6
expected = [(factorial(j), j, factorial(j) - 1) for j in range(3, 8)]
expected.append((10, 6, 7))
residues = set()
for k, i, j in sorted(expected):
    pairs = {(0, k), (k, 0), (1, k), (k, 1), (i, j), (j, i)}
    assert len(pairs) == 6 and all(0 <= x <= bound and 0 <= y <= bound for x, y in pairs)
    target = factorial(k)
    assert all(factorial(x) * factorial(y) == target for x, y in pairs)
    residues.add(target % modulus)
    print(f"{k}!:", sorted(pairs))
assert len(residues) == len(expected) == report["occupied_residues_by_multiplicity"]["6"]
