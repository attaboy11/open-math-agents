"""Verify all ternary branch exclusions using Python integer arithmetic.

A row [d,edges,p,u,v] excludes e=d times any positive odd integer.
Source 0 represents 1+3^d, a divisor of 1+3^e. Every other source q
represents 1+q. Each prime factor q>3 in a path must be in the support
on the right of the product equation of H3. Its own source then occurs
on the left. The two final sources force p^2 into the left side while
p>3 occurs at most once on the right. For u=v we check the square
directly. Every edge source must already be available.
"""
from collections import defaultdict
from fractions import Fraction
import gzip
import json
from math import prod
from pathlib import Path

from primality import prove

if not __debug__:
    raise RuntimeError("Run without -O so that arithmetic assertions are active")

data = json.loads(gzip.decompress(Path(__file__).with_name("ternary.json.gz").read_bytes()))
proved = prove(data["lucas"], data["ecpp"])


def check_path(d, edges, p, u, v):
    available = {0}

    def divides(s, f):
        assert s in available
        return pow(3, d, f) == f - 1 if s == 0 else (s+1) % f == 0

    for s, q in edges:
        assert q > 3 and q in proved and divides(s, q)
        available.add(q)
    assert p > 3 and p in proved and divides(u, p) and divides(v, p)
    if u == v:
        assert divides(u, p*p)


layers = defaultdict(set)
bases = set()
for row in data["exclusions"]:
    d = row[0]
    assert d > 0 and d % 2 == 0 and d not in bases
    check_path(*row)
    bases.add(d)
    low = d & -d
    k = low.bit_length() - 1
    odd = d // low
    assert k > 0 and odd % 2 == 1 and (odd == 1 or odd in proved)
    layers[k].add(odd)


def covered(e):
    return any(e % (2*d) == d for d in bases if d <= e)


gaps = [e for e in range(8, 901, 2) if not covered(e)]
assert gaps == [764]
print(len(proved), "primes checked including 2 by definition,",
      len(data["lucas"]), "Lucas and", len(data["ecpp"]), "elliptic steps")
print(len(bases), "base exclusions")
print("Gaps among even exponents from 8 through 900:", *gaps)
print("Covered in 8..900:", len(range(8, 901, 2)) - len(gaps), "of", len(range(8, 901, 2)))

# Each d is 2^k or 2^k times an odd prime. Among even numbers the
# relative density with v2(e)=k is 2^-k. Within a layer, CRT gives
# the fraction avoiding all bases as the product of (p-1)/p.
density = Fraction()
for k, odds in sorted(layers.items()):
    excluded = 1 - Fraction(prod(p-1 for p in odds), prod(odds))
    density += excluded / (2**k)
    print("v2 =", k, "bases", len(odds), "conditional coverage",
          round(float(100*excluded), 8), "percent")

assert density > Fraction(9, 10)
print("Certified relative density among even exponents:",
      round(float(100*density), 10), "percent")
