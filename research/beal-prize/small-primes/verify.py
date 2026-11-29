"""Verify every prime-base triple, uniformly over all exponents >= 3."""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json


@cache
def powers(base, modulus):
    """Return every attainable power modulo modulus, including its transient."""
    out = set()
    value = pow(base, 3, modulus)
    while value not in out:
        out.add(value)
        value = value * base % modulus
    return out


def orbit_excludes(bases, modulus):
    a, b, c = (powers(x, modulus) for x in bases)
    return all((x + y) % modulus not in c for x in a for y in b)


def stage_modulus(bases, period, modulus):
    """Largest divisor of modulus for which all powers are period-stable from 3."""
    divisor = modulus
    for b in bases:
        delta = pow(b, 3 + period, modulus) - pow(b, 3, modulus)
        divisor = gcd(divisor, delta)
    return divisor


def lift_excludes(bases, periods, moduli):
    full_modulus = prod(moduli)
    survivors = [(0, 0, 0)]
    prev = 1
    for period in periods:
        if period <= prev or period % prev:
            raise ValueError(f'invalid period refinement {prev} -> {period}')
        m = stage_modulus(bases, period, full_modulus)
        # If b^(3+D) = b^3 modulo m, multiply by successive b's to get
        # b^(e+D) = b^e for every e>=3, even for noninvertible bases.
        @cache
        def values(base, residue):
            return [(r, pow(base, 3 + r, m)) for r in range(residue, period, prev)]

        @cache
        def right_table(residue):
            table = defaultdict(list)
            for r, value in values(bases[2], residue):
                table[value].append(r)
            return table

        lifted = []
        for x, y, z in survivors:
            right = right_table(z)
            for i, a in values(bases[0], x):
                for j, b in values(bases[1], y):
                    for k in right.get((a + b) % m, ()):
                        lifted.append((i, j, k))
        survivors = lifted
        if not survivors:
            return True
        prev = period
    return False


def main():
    doc = json.loads(Path(__file__).with_name('certificates.json').read_text())
    if doc['prime_bound'] != 97:
        raise ValueError('the claimed prime bound is 97')
    primes = [n for n in range(2, 98) if all(n%d for d in range(2, isqrt(n)+1))]
    special = {tuple(row['triple']): row for row in doc['lift_certificates']}
    if len(special) != len(doc['lift_certificates']):
        raise ValueError('duplicate specialist certificate')
    counts = {31: [0, 0], 47: [0, 0], 97: [0, 0]}
    for triple in combinations(primes, 3):
        for right in triple:
            left = tuple(p for p in triple if p != right)
            bases = (*left, right)
            simple = any(orbit_excludes(bases, m) for m in doc['orbit_moduli'])
            if not simple:
                record = special.pop(bases)
                if not lift_excludes(bases, record['period_chain'], record['moduli']):
                    raise ValueError(f'unexcluded equations with bases {bases}')
            for cap, pair in counts.items():
                if max(bases) <= cap:
                    pair[0 if simple else 1] += 1
    if special:
        raise ValueError('unused specialist certificates')
    for cap, (easy, refined) in counts.items():
        print(f'{cap}: {easy+refined} excluded ({easy} orbit, {refined} lifted)')
    if [sum(x) for x in counts.values()] != [495, 1365, 6900]:
        raise ValueError('incomplete base coverage')


if __name__ == '__main__':
    main()
