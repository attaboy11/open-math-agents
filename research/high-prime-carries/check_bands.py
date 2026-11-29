"""Count the cubic sector of Erdős 396 H1 in two directions."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt


def iroot(n, degree):
    """Largest integer x with x**degree <= n."""
    lo, hi = 0, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def sieve(n):
    spf = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if spf[p] == p:
            for j in range(p * p, n + 1, p):
                if spf[j] == j:
                    spf[j] = p
    return spf


def band_incidents(k, B, M, T, primes):
    """Enumerate (t,i,p) in cofactor bands, using the progression for p."""
    X = M*T
    D = (X.bit_length() - 1).bit_length() + 1
    least_high = iroot(X, D) + 1
    marked = set()
    for i in range(k + 1):
        limit = X - 1 - i
        for c in range(1, iroot(limit**2, 3) + 1):
            g = gcd(c, M)
            if (i + 1) % g:
                continue
            mod = M // g
            residue = (-(i + 1) // g * pow(c // g, -1, mod)) % mod if mod > 1 else 0
            a = 0
            while a * (2*a + 1) <= c:
                lo = max(B+1, 2*i+1, least_high, 2*a+1, 2*c//(2*a+1)+1)
                hi = min(limit//c, c//a) if a else limit//c
                for j in range(bisect_left(primes, lo), bisect_right(primes, hi)):
                    p = primes[j]
                    if p % mod != residue:
                        continue
                    t = (p*c+i+1)//M - 1
                    triple = (t, i, p)
                    assert triple not in marked
                    marked.add(triple)
                a += 1
    return marked


def direct(k, B, M, T, spf):
    """Test the registered carry condition directly on prime divisors of n-i."""
    X = M*T
    D = (X.bit_length() - 1).bit_length() + 1
    cubic, all_high = set(), set()
    for t in range(T):
        n = M*(t+1)-1
        for i in range(k + 1):
            y = n-i
            rest = y
            while rest > 1:
                p = spf[rest]
                while rest % p == 0:
                    rest //= p
                if p <= max(B, 2*i) or p**D <= X or n % p != i:
                    continue
                c = y//p
                power = p
                while power <= 2*c and 2*(c % power) < power:
                    power *= p
                if power > 2*c:
                    all_high.add((t, i, p))
                    if y < p**3:
                        cubic.add((t, i, p))
    return cubic, all_high


def check(k, B, M, T):
    assert k < B and B >= 2 and M > k + 1
    X = M*T
    spf = sieve(X)
    primes = [p for p in range(2, X + 1) if spf[p] == p]
    assert all(M % p for p in primes if p > B)
    cubic, all_high = direct(k, B, M, T, spf)
    assert band_incidents(k, B, M, T, primes) == cubic
    hits = Counter((t, i) for t, i, p in cubic)
    assert all(1 <= n <= 2 for n in hits.values())
    double = sum(n == 2 for n in hits.values())
    assert len(hits) == len(cubic) - double
    cubic_bad = len({t for t, _, _ in cubic})
    all_bad = len({t for t, _, _ in all_high})
    survivors = T-all_bad
    ratio = Fraction(B*survivors,(2*(k+1)+1)*T)
    return k,B,M,T,len(cubic),double,cubic_bad,all_bad,survivors,ratio


if __name__ == '__main__':
    print('k B M T | cubic triples, double (t,i), cubic bad t, all high bad t, all survivors, fraction of H1 threshold')
    for k,B,M,T in [(0,2,2,1),(0,31,2,4096),(1,31,4,4096),(1,31,4,65536),(2,127,6,32768),
                    (2,19,12,16384),(3,127,12,16384),
                    (1,257,4,65536),(2,257,6,32768),(3,257,12,16384),
                    (1,1021,4,65536),(2,1021,6,32768),(3,1021,12,16384)]:
        print(*check(k,B,M,T))
