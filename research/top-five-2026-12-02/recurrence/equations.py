"""Derive a polynomial differential equation from a radical generating function."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import time

import sympy as sp

X, S = sp.symbols("X S")


def expression(source):
    """Read integer polynomial expressions in X and S from the cited Lean files."""
    def parse(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return sp.Integer(node.value)
        if isinstance(node, ast.Name) and node.id in {"X", "S"}:
            return {"X": X, "S": S}[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -parse(node.operand)
        if isinstance(node, ast.BinOp):
            left, right = parse(node.left), parse(node.right)
            if isinstance(node.op, ast.Add):
                return left + right
            if isinstance(node.op, ast.Sub):
                return left - right
            if isinstance(node.op, ast.Mult):
                return left * right
            if isinstance(node.op, ast.Pow) and right.is_Integer and right >= 0:
                return left ** right
        raise ValueError(f"Unexpected polynomial syntax: {ast.dump(node)}")

    return parse(ast.parse(source.strip().replace("^", "**"), mode="eval").body)


def polynomial(e):
    return sp.Poly(e, X, domain=sp.QQ)


def linear_coefficients(e):
    r = sp.Poly(e, S)
    if r.degree() > 1:
        raise ValueError("Expected an expression affine in the radical.")
    return polynomial(r.nth(0)), polynomial(r.nth(1))


def canonical(triple):
    common = sp.gcd(sp.gcd(triple[0], triple[1]), triple[2])
    if common.is_zero:
        raise ValueError("Degenerate differential equation.")
    reduced = [t.exquo(common) for t in triple]
    scale = next(t.LC() for t in reduced if not t.is_zero)
    return tuple(t.mul_ground(1/scale) for t in reduced)


def derive(p, denominator, numerator):
    """From (c+e S)G=i+j S and S²=p, return u,v,r with uG'+vG=r."""
    c, e = linear_coefficients(denominator)
    i, j = linear_coefficients(numerator)
    if e.is_zero:
        d, a, b = c, i, j
    else:
        d, a, b = c*c - e*e*p, i*c - j*e*p, j*c - i*e
    if d.is_zero:
        raise ValueError("The chosen conjugate has identically zero norm.")
    if b.is_zero:
        return canonical((polynomial(0), d, a))
    kernel = 2*p*b.diff() + b*p.diff()
    u = 2*p*b*d
    v = 2*p*b*d.diff() - kernel*d
    rhs = 2*p*b*a.diff() - kernel*a
    return canonical((u, v, rhs))


def check_file(path):
    content = path.read_bytes()
    text = content.decode()
    goal = " ".join(text.split("theorem key ", 1)[1].split(":= by", 1)[0].split())
    hypotheses, expected = goal.split(") :", 1)
    source = re.search(r"\(hS : S \^ 2 = (.*?)\) \(hG : G \* \((.*?)\) = (.*)$", hypotheses)
    answer = re.fullmatch(r"\((.*?)\) \* derivative ℚ G \+ \((.*?)\) \* G = (.*)", expected.strip())
    if not source or not answer:
        raise ValueError(f"Unsupported theorem layout in {path}")
    p, den, num = (expression(s) for s in source.groups())
    computed = derive(polynomial(p), den, num)
    target = canonical(tuple(polynomial(expression(s)) for s in answer.groups()))
    if computed != target:
        raise AssertionError(str(path))
    return {"file": path.name, "sha256": hashlib.sha256(content).hexdigest(),
            "equation_u_v_rhs": [[str(poly.nth(j)) for j in range(int(poly.degree())+1)]
                                 if not poly.is_zero else ["0"] for poly in computed]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    manifest = Path(__file__).with_name("sources.txt")
    paths = [args.repo/p for p in manifest.read_text().splitlines()]
    start = time.perf_counter()
    cases = [check_file(p) for p in paths]
    result = {"matched": len(cases), "seconds": round(time.perf_counter()-start, 4),
              "sympy": sp.__version__, "cases": cases}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(f"Matched {len(cases)} source equations in {result['seconds']} seconds.")


if __name__ == "__main__":
    main()
