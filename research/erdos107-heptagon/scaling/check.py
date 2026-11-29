"""Replay a signed uniform-scale certificate, independently interpolating the orientations."""

import argparse
from fractions import Fraction
from functools import lru_cache, reduce
from hashlib import sha256
from math import gcd
from pathlib import Path
import json, sys
import z3


def validate(path, compact):
    payload = path.read_bytes()
    data = json.loads(payload)
    pts = data["points"]
    n = len(pts)
    moving = set(data["moving"])
    sign = data["scale_sign"]
    if sign not in (-1, 1):
        raise ValueError("Invalid signed half-space")
    if len(moving) != len(data["moving"]) or not moving <= set(range(n)):
        raise ValueError("Invalid moving labels")
    original = path.resolve().parent.parent / "translation" / data["input"]
    original_bytes = original.read_bytes()
    original_data = json.loads(original_bytes)
    assert sha256(original_bytes).hexdigest() == data["input_sha256"]
    assert pts == original_data["points"] and data["moving"] == original_data["moving"]

    def locate(i, s, u, v):
        x, y = pts[i]
        return (s * x + u, s * y + v) if i in moving else (x, y)

    @lru_cache(None)
    def row(i, j, k):
        moving_count = sum(t in moving for t in (i, j, k))

        def evaluate(s, u, v):
            a, b, c = [locate(t, s, u, v) for t in (i, j, k)]
            orientation = (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1])
            factor = abs(s) if moving_count == 2 else s * s if moving_count == 3 else 1
            assert orientation % factor == 0
            return orientation // factor

        origin = evaluate(sign, 0, 0)
        ds = (evaluate(2 * sign, 0, 0) - origin) * sign
        du = evaluate(sign, 1, 0) - origin
        dv = evaluate(sign, 0, 1) - origin
        constant = origin - ds * sign
        assert 3 * sign * ds + 2 * du - 3 * dv + constant == evaluate(3 * sign, 2, -3)
        r = (ds, du, dv, constant)
        g = abs(reduce(gcd, r)) or 1
        return tuple(v // g for v in r)

    s, u, v = z3.Reals("s u v")

    @lru_cache(None)
    def expression(r):
        a, b, c, d = r
        return z3.Sum(
            *([d] + [a * s] * bool(a) + [b * u] * bool(b) + [c * v] * bool(c))
        )

    solver = z3.SolverFor("QF_LRA")
    solver.add(s * sign > 0)
    witnesses = data["witnesses"]
    tags = []
    tag_to_object = {}
    for ix, w in enumerate(witnesses):
        if len(w) != 7 or len(set(w)) != 7 or not set(w) <= set(range(n)):
            raise ValueError("Invalid heptagon")
        # Reconstruct the defining half-spaces from edge-versus-vertex tests.
        # This differs from the generator, which used all cyclic triples.
        inequalities = {
            row(a, w[(i + 1) % 7], b)
            for i, a in enumerate(w)
            for b in w
            if b not in (a, w[(i + 1) % 7])
        }
        if any(not any(r[:3]) and r[3] <= 0 for r in inequalities):
            continue
        bad = z3.Or([expression(r) < 0 for r in inequalities if any(r[:3])])
        tag = z3.Bool("w" + str(ix))
        tags.append(tag)
        tag_to_object[str(tag)] = ("w", w)
        solver.add(z3.Implies(tag, bad))
    for index, t in enumerate(data["collinearities_removed"]):
        assert len(set(t)) == 3 and set(t) <= set(range(n))
        r = row(*t)
        if not any(r[:3]):
            raise ValueError("Permanent degeneracy or invalid boundary")
        tag = z3.Bool("d" + str(index))
        tags.append(tag)
        tag_to_object[str(tag)] = ("d", t)
        solver.add(z3.Implies(tag, expression(r) != 0))
    result = solver.check(*tags)
    report = {
        "file": path.name,
        "input_sha256": sha256(payload).hexdigest(),
        "signed_scale": sign,
        "witnesses": len(witnesses),
        "explicit_genericity_guards": len(data["collinearities_removed"]),
        "solver": z3.get_version_string(),
        "replay": str(result),
    }
    if result == z3.unsat:
        core = [str(t) for t in solver.unsat_core()]
        # Replay the smaller unsatisfiable set a second time.
        assert solver.check(*[z3.Bool(t) for t in core]) == z3.unsat
        report.update(
            core_heptagons=sum(tag_to_object[t][0] == "w" for t in core),
            core_boundary_guards=sum(tag_to_object[t][0] == "d" for t in core),
        )
        if compact:
            data["witnesses"] = [
                tag_to_object[t][1] for t in core if tag_to_object[t][0] == "w"
            ]
            data["collinearities_removed"] = [
                tag_to_object[t][1] for t in core if tag_to_object[t][0] == "d"
            ]
            data["status"] = "covered"
            data.pop("models", None)
            compact.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    elif result == z3.sat:
        model = solver.model()
        A, B, C = (
            model.eval(x, model_completion=True).as_fraction() for x in (s, u, v)
        )
        report["uncovered_model"] = [str(x) for x in (A, B, C)]
        if data.get("status") == "candidate":
            A, B, C = map(Fraction, data["parameters"])
            assert A * sign > 0
            loc = [locate(i, A, B, C) for i in range(n)]
            sys.path.insert(0, str(path.resolve().parent.parent / "translation-review"))
            from verify import Family

            report["candidate_parameters"] = data["parameters"]
            report["independent_hull_enumeration"] = Family(
                {"points": loc, "moving": []}
            ).direct(0, 0)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--compact", type=Path)
    args = parser.parse_args()
    print(json.dumps(validate(args.certificate, args.compact), indent=2))
