"""Exact search for small suppliers in a unitary-perfect-number support.
Python >=3.9, standard library, no numerical tolerance or probable-prime tests.
See SUPPLIERS.md for proofs of pruning rules and external prerequisites.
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
TARGET = 2 / (g(2**1433) * g(3**764))
LARGE = 3**126 - 1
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
    # Mode 0 tests <=3 ordinary primes plus the reserved ones.
    # Mode 3 varies the ordinary budget to four with two reserved primes.
    # Modes 1/2 designate 5 or 41 as a spent ternary root.
    spent = {0: frozenset(), 1: frozenset([5]), 2: frozenset([41]), 3: frozenset()}[mode]
    must = spent | ({7} if mode == 2 else set())
    assert 41 <= limit < min(extra)
    primes = [p for p in range(5, limit+1) if prime(p) and children(p) is not None]
    ordinary = [p for p in primes if p % 3 == 2]
    reserve = prod(C(p) for p in extra)
    budget = (3, 5, 5, 4)[mode]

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
    groups = Counter(tuple(p for p in row if p % 3 == 2) for row in rows)
    for key in sorted(groups):
        print(f"  {key} x {groups[key]}")
    common = set.intersection(*(set(row) for row in rows)) if rows else set()
    print("  common primes", sorted(common))
    return groups, common, rows


if __name__ == '__main__':
    G0, M0, R0 = enumerate_prefixes(0, 300, [8192, LARGE])
    G1, M1, R1 = enumerate_prefixes(1, 1000, [LARGE])
    G2, M2, R2 = enumerate_prefixes(2, 1000, [LARGE])
    G3, M3, R3 = enumerate_prefixes(3, 1000, [8192, LARGE])
    assert M3 == {5, 7}
    assert all(len(s) in (3, 4) for s in G3)
    assert sorted(s for s in G3 if len(s) == 3) == [(5, 11, 17), (5, 11, 23)]
    assert set(G0) == {(5, 11, 17), (5, 11, 23)}
    assert {5, 7, 11, 13, 19, 31} <= M0
    assert set(G1) == {(5, 11, 17, 23, p) for p in (47, 53, 71, 107, 137, 191, 257)}
    assert {5, 7, 11, 13, 17, 23, 31, 43} <= M1
    assert set(G2) == {tuple(sorted((5, 11, 17, 41, p))) for p in (23, 47, 53)}
    assert {5, 7, 11, 17, 19, 31, 37, 41} <= M2
    # Cross-check the elementary deductions in the final section.
    assert all(prime(p) for p in (19, 87211, 21803, 79))
    assert (2**27+1) % (19*87211) == 0
    assert 87212 % 21803 == 21804 % 79 == 0
    assert (2**9+1) % 19 == 20 % 5 == 38 % 19 == 0
    assert (2**5+1) % 11 == 44 % 11 == 0
    assert (3**2+1) % 5 == (3**4+1) % 41 == 42 % 7 == 0

    def valuation(n, p):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return k

    for groups, k, forced in ((G1, 1, {5}), (G2, 2, {41})):
        for charges in groups:
            assert sum(valuation(p+1, 3) for p in charges) <= 8
            possible = set()
            for p in charges:
                order = next(i for i in range(1, p) if pow(3, i, p) == 1)
                if valuation(order, 2) == k+1:
                    possible.add(p)
            assert forced <= possible <= (forced | ({53} if k == 1 else set()))

    for mode, rows, digest in [
        (1, R1, "4d04f00fb8b8e3a7937ee973300d25e329be9ba24bb6889b54fe38a5d056b039"),
        (2, R2, "9209fe1d105cccc6c6907b86b603467b0a99b9748e472fc0e02009eb2696c61f"),
        (3, R3, "fc8bc472fb819766dc1a978bf12183bf1dfeb04816803f8a61058fade3a93bac"),
    ]:
        result = "".join(" ".join(map(str, row))+"\n" for row in rows).encode("ascii")
        assert sha256(result).hexdigest() == digest
        name = f"seeds{mode}"
        Path(name).write_bytes(result)
        print(name, digest)
