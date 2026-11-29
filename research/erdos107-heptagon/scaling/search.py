"""Find a general-position zero or certify a full signed-scale half-space cover."""

import argparse
from functools import lru_cache, reduce
from hashlib import sha256
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import json, sys
import z3

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "translation"))
from search import heptagons, det


def wedge(p, q):
    return p[0] * q[1] - p[1] * q[0]


def primitive(values):
    g = reduce(gcd, values) or 1
    return tuple(t // abs(g) for t in values)


def orient_rows(points, moving, scale_sign):
    @lru_cache(None)
    def row(i, j, k):
        ids = [i, j, k]
        nm = sum(x in moving for x in ids)
        if nm in (0, 3):
            return (
                0,
                0,
                0,
                (
                    1
                    if det(*(points[x] for x in ids)) > 0
                    else -1
                    if det(*(points[x] for x in ids)) < 0
                    else 0
                ),
            )
        # By cyclic permutation put the exceptional point last.
        while (ids[-1] in moving) != (nm == 1):
            ids.append(ids.pop(0))
        p, q, r = (points[x] for x in ids)
        d = (q[0] - p[0], q[1] - p[1])
        if nm == 1:
            return primitive((wedge(d, r), -d[1], d[0], -wedge(d, p)))
        return primitive(
            tuple(scale_sign * x for x in (-wedge(d, p), d[1], -d[0], wedge(d, r)))
        )

    return row


def positions(points, moving, s, u, v):
    D = lcm(s.denominator, u.denominator, v.denominator)
    S, U, V = int(s * D), int(u * D), int(v * D)
    return [
        (S * x + U, S * y + V) if i in moving else (D * x, D * y)
        for i, (x, y) in enumerate(points)
    ]


def run(file, sign, dest):
    data = json.loads(file.read_text())
    points = data["points"]
    moving = set(data["moving"])
    assert all(type(t) == int for p in points for t in p)
    row = orient_rows(points, moving, sign)
    s, u, v = z3.Reals("s u v")

    @lru_cache(None)
    def expr(a, b, c, d):
        return sum(k * x for k, x in [(a, s), (b, u), (c, v)] if k) + d

    solver = z3.SolverFor("QF_LRA")
    solver.add(s * sign > 0)
    known = set()
    clauses = {}
    active = []
    zeros = []
    models = 0

    def add(w):
        w = tuple(w)
        if w in known:
            return
        known.add(w)
        constraints = set(row(*t) for t in combinations(w, 3))
        if any(not any(l[:3]) and l[3] <= 0 for l in constraints):
            return
        # A generic placement has no zero triple. The complement of this strict
        # witness region is equivalent there to one of the variable signs being negative.
        variable = tuple(sorted(l for l in constraints if any(l[:3])))
        if variable in clauses:
            return
        clause = z3.Or([expr(*l) < 0 for l in variable])
        clauses[variable] = w
        solver.add(clause)
        active.append(w)

    def report(status, params=()):
        payload = {
            "input": file.name,
            "input_sha256": sha256(file.read_bytes()).hexdigest(),
            "points": points,
            "moving": sorted(moving),
            "scale_sign": sign,
            "status": status,
            "witnesses": active,
            "collinearities_removed": zeros,
            "models": models,
        }
        if params:
            payload["parameters"] = list(map(str, params))
        dest.write_text(json.dumps(payload, separators=(",", ":")) + "\n")

    # The sparse seed leaves many unconstrained cells but cheaply eliminates most
    # obviously convex placements before the cutting-plane loop.
    for w in data["witnesses"][::17]:
        add(w)
    while True:
        status = solver.check()
        if status == z3.unsat:
            report("covered")
            print("covered", file.name, sign, len(active), models, flush=True)
            return
        if status != z3.sat:
            raise RuntimeError(str(status))
        model = solver.model()
        params = [model.eval(x, model_completion=True).as_fraction() for x in (s, u, v)]
        ss, uu, vv = params
        pts = positions(points, moving, *params)
        found = heptagons(pts, cap=5)
        if found:
            for w in found:
                for ids in combinations(w, 3):
                    a, b, c, d = row(*ids)
                    assert a * ss + b * uu + c * vv + d > 0
                add(w)
        else:
            bad = [
                list(t)
                for t in combinations(range(len(pts)), 3)
                if not det(*(pts[x] for x in t))
            ]
            if not bad:
                report("candidate", params)
                print("CANDIDATE", params, flush=True)
                return
            for t in bad:
                a, b, c, d = row(*t)
                if not (a or b or c):
                    raise ValueError("permanent degeneracy")
                solver.add(expr(a, b, c, d) != 0)
                zeros.append(t)
        models += 1
        if models % 50 == 0:
            report("searching")
            print(file.name, sign, models, len(active), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("base", type=Path)
    cli.add_argument("sign", type=int, choices=[1, -1])
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    run(args.base, args.sign, args.out)
