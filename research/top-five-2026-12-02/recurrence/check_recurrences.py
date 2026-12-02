"""Certify linear-index recurrences symbolically and check their lower endpoints independently."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
from equations import X, S, derive, polynomial


def poly(coeffs):
    return polynomial(sum(c * X**j for j, c in enumerate(coeffs)))


def at(seq, j):
    return seq[j] if 0 <= j < len(seq) else 0


def expand(fixture, length):
    """Compute S²=P with S(0)=1, followed by formal series division in D G=A+B S."""
    d, a, b, p = [fixture[k] for k in ('D', 'A', 'B', 'P')]
    order = next(i for i, c in enumerate(d) if c)
    radical = [Fraction(1)]
    assert at(p, 0) == 1
    for n in range(1, length+order):
        radical.append(Fraction(at(p, n) - sum(radical[j]*radical[n-j] for j in range(1, n)))/2)
    numerator = [at(a, n)+sum(c*at(radical, n-j) for j, c in enumerate(b))
                 for n in range(length+order)]
    assert not any(numerator[:order])
    g = []
    for n in range(length):
        remainder = numerator[n+order] - sum(c*at(g, n-j)
                                              for j, c in enumerate(d[order+1:], 1))
        g.append(Fraction(remainder, d[order]))
    return g


def certify(fixture):
    d, a, b, p = (poly(fixture[k]) for k in ('D', 'A', 'B', 'P'))
    # Use the normalized input recorded from the proof's actual algebraic hypotheses.
    u, v, r = derive(p, d.as_expr(), a.as_expr()+b.as_expr()*S)
    recurrence = fixture['recurrence_constant_slope_by_lag']
    n0 = fixture['registered_min_n']
    assert n0 >= len(recurrence)-1
    # [X^n](U G' + V G) = sum_j (c_j + s_j*n) [X^(n-j)]G.
    desired_u = poly([0] + [s for c,s in recurrence])
    desired_v = poly([c+j*s for j,(c,s) in enumerate(recurrence)])
    assert not u.is_zero and desired_u*v == u*desired_v
    low_terms = (desired_u*r).exquo(u)
    assert low_terms.is_zero or low_terms.degree() < n0
    # Since Q[[X]] is a domain, cancellation of u leaves precisely these low terms.
    g = expand(fixture, 65)
    for n in range(65):
        z = sum((c+s*n)*at(g,n-j) for j,(c,s) in enumerate(recurrence))
        assert z == low_terms.nth(n)
    return dict(target=fixture['target'], for_all_n_at_least=n0,
                rhs_polynomial=str(low_terms.as_expr()), independent_coefficients=65,
                first_coefficients=list(map(str, g[:7])))


if __name__ == '__main__':
    q = argparse.ArgumentParser(description=__doc__)
    q.add_argument('fixtures', type=Path)
    q.add_argument('--output', type=Path)
    args = q.parse_args()
    results = [certify(j) for j in json.loads(args.fixtures.read_text())['targets']]
    payload = json.dumps(results, indent=2)+'\n'
    if args.output:
        args.output.write_text(payload)
    print(payload, end='')
