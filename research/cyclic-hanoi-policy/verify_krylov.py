"""Certify the root lengths of an alternating Hanoi route policy for all n >= base_n.

This checks the arithmetic of the supplied policy and its given base lengths.
Legality of the templates and correctness of the base lengths are separate obligations.

After the initial terms, the even state consists of the even policy vector, the
constant 1, and the last five target values. Its two-level update T is linear over
the rationals, as are the even and next odd discrepancies. By Cayley-Hamilton,
if a linear observable vanishes on v, Tv, ..., T^(d-1)v in dimension d, it
vanishes on all iterates. An optional polynomial P with P(T)v=0, verified in
every coordinate, gives the same implication using degree(P) initial checks.

The policy with 34 even and 36 odd classes admits the shorter certificate:
    python verify_krylov.py policy.json --annihilator -4 4 3 -1 -3 1
"""
import argparse
import json
from pathlib import Path


INITIAL = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int


def validate(policy):
    base = policy['base_n']
    rules = policy['rules']
    roots = policy['root']
    require(integer(base) and base >= 8 and base % 2 == 0, 'base_n must be even and at least 8')
    require(len(rules) == len(roots) == 2, 'expected even and odd rules and roots')
    for parity, family in enumerate(rules):
        root = roots[parity]
        require(integer(root) and 0 <= root < len(family), 'root index out of bounds')
        for rule in family:
            cost = rule['cost']
            require(integer(cost) and 0 <= cost <= 3, 'invalid route cost')
            require(all(integer(c) and 0 <= c < len(rules[1-parity]) for c in rule['children']),
                    'child index out of bounds')
    values = policy['base_values']
    require(len(values) == len(rules[0]) and all(integer(v) and v >= 0 for v in values),
            'invalid even base vector')


def update(family, values, one):
    return [rule['cost'] * one + sum(values[c] for c in rule['children']) for rule in family]


def shift(window):
    return window[1:] + [window[-1] + window[-2] + window[-3] - 2 * window[0]]


def certify(policy, polynomial=None):
    validate(policy)
    rules = policy['rules']
    roots = policy['root']
    n = policy['base_n']
    values = policy['base_values']
    start = max(12, n)
    while n < start:
        require(values[roots[n % 2]] == INITIAL[n], f'initial discrepancy at n={n}')
        n += 1
        values = update(rules[n % 2], values, 1)
    target = INITIAL[-5:]
    for _ in range(12, start + 1):
        target = shift(target)
    state = values + [1] + target
    dimension = len(state)
    if polynomial is None:
        checks = dimension
    else:
        require(len(polynomial) >= 2 and all(integer(a) for a in polynomial) and polynomial[-1] != 0,
                'supply integer coefficients in ascending degree with nonzero leading coefficient')
        checks = len(polynomial) - 1
        relation = [0] * dimension
    for j in range(checks + (polynomial is not None)):
        if polynomial is not None:
            relation = [x + polynomial[j] * y for x, y in zip(relation, state, strict=True)]
            if j == checks:
                break
        values, one, target = state[:-6], state[-6], state[-5:]
        odd_values = update(rules[1], values, one)
        odd_target = shift(target)
        require(values[roots[0]] == target[-1], f'even discrepancy at n={start+2*j}')
        require(odd_values[roots[1]] == odd_target[-1], f'odd discrepancy at n={start+2*j+1}')
        state = update(rules[0], odd_values, one) + [one] + shift(odd_target)
    if polynomial is not None:
        require(all(x == 0 for x in relation), 'polynomial fails to annihilate the full state')
    return dict(base_n=policy['base_n'], homogeneous_start=start, dimension=dimension,
                even_and_odd_pairs_checked=checks, method='Cayley-Hamilton' if polynomial is None
                else 'verified integer annihilator', conclusion='policy root equals the target at every n >= base_n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('policy', type=Path, nargs='?', default=Path(__file__).with_name('policy.json'))
    parser.add_argument('--annihilator', type=int, nargs='+', metavar='COEFF',
                        help='integer polynomial coefficients, constant term first')
    args = parser.parse_args()
    with args.policy.open() as source:
        result = certify(json.load(source), args.annihilator)
    print(json.dumps(result, indent=2))
