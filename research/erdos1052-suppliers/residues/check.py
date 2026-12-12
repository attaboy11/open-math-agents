"""Verify the concrete prime trees in README.md. Python 3.10+, no dependencies."""
from math import gcd, isqrt, prod
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Enable assertions")


def trial(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def lucas(p, witness, factors):
    assert prod(factors) == p-1
    assert all(trial(q) for q in set(factors))
    assert pow(witness, p-1, p) == 1
    for q in set(factors):
        assert gcd(pow(witness, (p-1)//q, p)-1, p) == 1


left, right, last = [2**m-1 for m in (3, 7, 19)]
middle = 2*left*right-1
root = 2**31*middle*last-1
single = 2**61-1
assert all(trial(p) for p in (left, right, last, middle))
lucas(root, 12, [2, 3, 5, 5, 13, 53, 298451, 64863871])
lucas(single, 37, [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321])
assert single-root == 2**31*3*5**2*13*43*3389
for labels in [[single], [left, right, last, middle, root]]:
    assert len(set(labels)) == len(labels)
    assert all(p > 3 and p % 3 == 1 for p in labels)
    assert prod(Fraction(p+1, p) for p in labels) == Fraction(2**61, labels[-1])
    print('root', labels[-1], 'Mersenne leaves', sum(p & (p+1) == 0 for p in labels))
print('root difference', single-root)
print('shared residue modulo 2^31', root % 2**31)
