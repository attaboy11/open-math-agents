"""Exact search for small suppliers in a unitary-perfect-number support.
Python >=3.9, standard library, no numerical tolerance or probable-prime tests.
See README.md for proofs of pruning rules and external prerequisites.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import isqrt, prod
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertion checking enabled.")


@cache
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


@cache
def children(p):
    """Distinct prime factors of p+1 above 3. None for a repeated factor."""
    n = p + 1
    for d in (2, 3):
        while n % d == 0:
            n //= d
    out = set()
    d = 5
    while d*d <= n:
        if n % d == 0:
            n //= d
            if n % d == 0:
                return None
            out.add(d)
        d += 2
    if n > 1:
        out.add(n)
    return frozenset(out)


def g(p):
    return Q(p+1, p)


def B(p):
    return Q(p+1, p-1)


def C(p):
    return Q(2*p+2, 2*p-1)


# An exact lower bound for the required odd-prime product.
TARGET = 2 / (g(2**111) * g(3**239))
LARGE = 3**40 - 1
PURE = [2**j-1 for j in range(3, 21, 2) if prime(2**j-1)]
assert PURE == [7, 31, 127, 8191, 131071, 524287]
PURE_TAIL = 1 / (1-Q(8, 3*(2**21-2)))


@cache
def pure(cut):
    return PURE_TAIL * prod(B(p) for p in PURE if p > cut)


def continuation(p, cut, free):
    """Majorize a path starting just past the cut from an unused prime p."""
    k = (cut+1)//p + 1
    k += ((2 if p % 3 == 1 else 4) - k) % 6
    for _ in range(20):
        q = k*p-1
        if prime(q):
            kids = children(q)
            if kids is not None and all(t > cut or t in free for t in kids):
                return B(q)
        k += 6
    return B(k*p-1)  # permit the first untested candidate


def enumerate_prefixes(mode, limit, extra):
    # Mode 0 here has five ordinary slots and one reserved supplier.
    spent = {0: frozenset(), 1: frozenset([5]), 2: frozenset([41]), 3: frozenset()}[mode]
    must = spent | ({7} if mode == 2 else set())
    assert 41 <= limit < min(extra)
    primes = [p for p in range(5, limit+1) if prime(p) and children(p) is not None]
    ordinary = [p for p in primes if p % 3 == 2]
    reserve = prod(C(p) for p in extra)
    budget = 5

    @cache
    def unchosen(cut, k):
        candidates = [s for s in ordinary if s > cut] + [limit+1]*k
        return reserve * pure(cut) * prod(C(s) for s in candidates[:k])

    def upper(F, cut, k, free):
        return F * unchosen(cut, k) * prod(continuation(p, cut, free) for p in free)

    visited = 0
    rows = []

    def search(i, included, free, left, F):
        nonlocal visited
        visited += 1
        if F >= 2:
            return
        cut = limit if i == len(primes) else primes[i]-1
        if upper(F, cut, left, free) < TARGET:
            return
        if i == len(primes):
            rows.append(included)
            return
        p = primes[i]
        if p not in must:
            search(i+1, included, free, left, F)
        new_left = left - (p % 3 == 2)
        if new_left < 0 or not children(p) <= free:
            return
        after = ((free - children(p)) | {p}) - spent
        search(i+1, included + (p,), after, new_left, F * g(p))

    search(0, (), frozenset(), budget, Q(1))
    print(f"mode {mode}, cut {limit}, visited {visited}, surviving prefixes {len(rows)}")
    return rows


# Before using any information about the ordinary suppliers.
S=enumerate_prefixes(0,1000,[LARGE])
print(Counter(sum(p%3==2 for p in r) for r in S))
assert all(sum(p%3==2 for p in r) >= 3 for r in S)
raw=''.join(' '.join(map(str,r))+'\n' for r in S).encode()
print(sha256(raw).hexdigest())
Path('seeds0').write_bytes(raw)
