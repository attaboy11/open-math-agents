"""Replay the short clauses on ordered subdrawings using only integer arithmetic."""
from itertools import combinations
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent


def drawings():
    seeds = (HERE.parent / "search/inputs.txt").read_text().splitlines()
    for start in range(0, len(seeds), 34):
        name, *rows = seeds[start:start + 34]
        yield name, [tuple(map(int, row.split())) for row in rows]
    for name in ("primary", "compact"):
        rows = (HERE.parent / f"search/{name}.points").read_text().splitlines()
        yield name, [tuple(map(int, row.split())) for row in rows]


def signature(points):
    """Make x distinct with an orientation-preserving linear map, then sort."""
    scale = 1 + max(y for x, y in points) - min(y for x, y in points)
    ordered = sorted((scale * x + y, y) for x, y in points)
    assert len({x for x, y in ordered}) == len(points) == 33
    table = {}
    for i, j, k in combinations(range(33), 3):
        (a, u), (b, v), (c, w) = (ordered[t] for t in (i, j, k))
        determinant = (b - a) * (w - u) - (c - a) * (v - u)
        assert determinant
        table[i,j,k] = determinant > 0
    return table


def main():
    rules = json.loads((HERE / "small-clauses.json").read_text())["rules"]
    triples = list(combinations(range(9), 3))
    checks = 0
    groups = 0
    names = []
    for name, points in drawings():
        names.append(name)
        signs = signature(points)
        for stride in range(1,5):
            for first in range(33 - 8 * stride):
                labels = tuple(first + j * stride for j in range(9))
                local = [signs[tuple(labels[t] for t in triple)] for triple in triples]
                for rule in rules:
                    required = rule["required"]
                    assert any(local[abs(lit)-1] != (lit > 0) for lit in required)
                    checks += 1
                groups += 1
    return {"drawings":names,"nine_label_subdrawings":groups,"short_clauses_checked":checks,
            "violations":0,"rules_sha256":hashlib.sha256((HERE/"small-clauses.json").read_bytes()).hexdigest()}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
