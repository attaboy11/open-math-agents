#!/usr/bin/env python3
"""Replay the 9r⁴ residue sieve by direct integer arithmetic."""
from collections import Counter
from itertools import product


def main():
    moduli = (7, 13, 17, 91)
    assert all(pow(base, 12, modulus) == 1
               for base in (16, 81) for modulus in moduli)
    assert 74 % 7 == 4 and 74 % 13 == 9

    reasons = Counter()
    remaining = []
    for u, v in product(range(12), repeat=2):
        m = 9 * (2**u * 3**v)**4
        a, b, c, d = (m % modulus for modulus in moduli)
        if a in (1, 2):
            reasons[7] += 1
        elif b in (1, 3):
            reasons[13] += 1
        elif c in (2, 15):
            reasons[17] += 1
        else:
            assert d == 74 and c in (8, 9)
            remaining.append((u, v, c))
    assert reasons == {7: 96, 13: 32, 17: 8}
    assert {(u, v) for u, v, _ in remaining} == {
        (u, v) for u, v in product(range(12), repeat=2)
        if u % 3 == 2 and v % 6 == 4
    }
    assert len(remaining) == 8
    print('First matching modulus, in test order:', dict(reasons))
    print('Covered:', sum(reasons.values()), '/ 144')
    print('Remaining (u mod 12, v mod 12, M mod 17):', remaining)


if __name__ == '__main__':
    main()
