"""Rational path bounds for the e=764 branch of Erdős 1052 H3.

Requires sibling package erdos1052-divisor-cost/order/PacketLevels.py,
or a copy of that script in the same directory. See the accompanying notes.
"""
from fractions import Fraction as Q
from math import isqrt, prod
from functools import cache
from itertools import combinations
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError('Run without -O.')
sys.path.append(str(Path(__file__).resolve().parent.parent.parent /
                    'erdos1052-divisor-cost' / 'order'))
from PacketLevels import run

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))

def g(p):
    return Q(p+1,p)

def B(p):
    return Q(p+1,p-1)

def C(p):
    return Q(2*(p+1),2*p-1)

def factors(n):
    for i in range(2,n+1):
        while n%i == 0:
            yield i
            n //= i
        if n == 1:
            return

@cache
def H(p):
    """Assign each uncharged vertex to its smallest child, if any."""
    t = 2 if p%3 == 1 else 4
    r = Q(1)
    while t*p-1 < 20000:
        q = t*p-1
        if (prime(q) and t%7 and t%41 and
                all(d == 2 or d > p for d in factors(t))):
            r = max(r,H(q))
        t += 6
    return g(p)*max(r,B(t*p-1))

def v3(s):
    n = s+1
    j = 0
    while n%3 == 0:
        n //= 3
        j += 1
    return j

def possible(p):
    if not prime(p) or p in (7,41):
        return False
    f = [d for d in factors(p+1) if d>3]
    return len(set(f)) == len(f) and all(possible(q) for q in f)

def targets():
    D = (3**764+1)//82
    assert D*82 == 3**764+1
    for c in range(8):
        k = (D//3**c).bit_length()
        F = Q(3**c*2**k,D)
        assert 1 < F < 2
        yield F

# The earlier lower bounds a>=1433 and v3(a)<=2 are more than enough.
# The constants a>=64 and v3(a)<=2 also suffice here.
EPS = g(2**64)*g(3**764)*C(3**140-1)
M = Q(41,24)
N = M/EPS
assert all(not prime(2**m-1) for m in (9,11))
P = H(31)*H(127)/(1-Q(8,3*(2**13-2)))

def verify():
    # If an unreserved supplier lies above the cutoff, use C on that
    # supplier and the top three gains on everything else.
    cut = 100
    eligible = [p for p in range(5,cut+1,6) if possible(p)]
    gains = sorted([H(p) for p in eligible]+[C(cut)]*4, reverse=True)
    assert P*prod(gains[:3])*C(cut) < N
    assert P*prod(gains[:3]) < N
    ordinary = []
    for E in combinations(eligible,4):
        # If s already divides a charged successor, it cannot have
        # an uncharged continuation too.
        gain = prod(g(s) if any((q+1)%s == 0 for q in E)
                    else H(s) for s in E)
        if P*gain >= N:
            ordinary.append(E)
    assert ordinary == [(5,11,17,v) for v in (23,47,53)]
    print('Remaining ordinary suppliers beyond 41:',ordinary)
    # Therefore the last one has valuation w>=764-3-1-7=753.
    assert max(sum(map(v3,E)) for E in ordinary) == 7
    # Even a single-descendant transport with slope A and intercept
    # -b where 0<=b<A would require A*(p-1)<3^764+1.
    # Compare 1+b+A, a positive multiple of 3^753.
    R = 3**753
    assert R*(R-2) > 2*(3**764+1)
    F = list(targets())
    stops = [run(c,F[c],F[c],cap=40,limit=1000,forbidden=(7,41))
             for c in range(4)]
    assert stops == [3,10,26,35]
    print('D costs 0 to 3 have empty frontiers at levels',stops)
    assert F[4] > M and F[6] > M
    survivors = []
    for E in ordinary:
        for r in range(5):
            for X in combinations(E,r):
                c = sum(map(v3,X))
                if c < 5 or c == 6:
                    continue
                Y = set(E)-set(X)
                if (prod(map(g,X)) <= F[c] <= P*prod(map(H,X))
                        and F[c]*P*prod(map(H,Y)) >= N):
                    survivors.append((E,X))
    print('Surviving splits:',survivors)
    assert not survivors

if __name__ == '__main__':
    verify()
