"""Read a quadratic series identity as JSON and emit an exact coefficient recurrence."""
import argparse
import json
import math
from fractions import Fraction
from pathlib import Path
from equations import X, S, derive, polynomial


def from_coefficients(values):
    if not isinstance(values, list) or any(type(c) is not int for c in values):
        raise ValueError("A polynomial must be a list of integer coefficients in ascending degree.")
    return sum(c * X**i for i, c in enumerate(values))


def recurrence(u, v, rhs):
    # Take coefficient m=n-shift; the largest possible series index is then n.
    shift = int(u.nth(0) != 0)
    terms = {}
    for (i,), value in u.terms():
        if value:
            lag = shift+i-1
            c, s = terms.get(lag, (0, 0))
            terms[lag] = c - lag*value, s + value
    for (i,), value in v.terms():
        if value:
            lag = shift+i
            c, s = terms.get(lag, (0, 0))
            terms[lag] = c+value, s
    terms = {j: pair for j, pair in sorted(terms.items()) if any(pair)}
    if not terms:
        raise ValueError("No nonzero coefficient constraint.")
    start = max(shift, max(terms))
    if not rhs.is_zero:
        start = max(start, int(rhs.degree())+shift+1)
    # Clear rational scalar factors so the published recurrence has integer weights.
    weights = [Fraction(w) for pair in terms.values() for w in pair]
    scale = math.lcm(*(w.denominator for w in weights))
    divisor = math.gcd(*(int(scale*w) for w in weights))
    first_c, first_s = next(iter(terms.values()))
    direction = 1 if (first_s or first_c) > 0 else -1
    factor = Fraction(direction*scale, divisor)
    return {"for_every_n_at_least": start, "terms": [
        {"lag": j, "constant": int(factor*c), "slope": int(factor*s)}
        for j,(c,s) in terms.items()]}


def generate(spec):
    p, c, e, a, b = [from_coefficients(spec[k]) for k in ('P','C','E','A','B')]
    u, v, r = derive(polynomial(p), c+e*S, a+b*S)
    return {"ode": {k: str(poly.as_expr()) for k,poly in zip(('u','v','r'), (u,v,r))},
            "recurrence": recurrence(u, v, r)}


if __name__ == '__main__':
    q = argparse.ArgumentParser(description=__doc__)
    q.add_argument('spec', type=Path, help='polynomial arrays P,C,E,A,B from (C+E S)G=A+B S, S²=P')
    args = q.parse_args()
    print(json.dumps(generate(json.loads(args.spec.read_text())), indent=2))
