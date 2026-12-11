"""Exact collision and forced closure checks for odd ternary exponents."""
from math import gcd, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

data = json.loads(Path(__file__).with_name('odd.json').read_text())
proved = {2}
for n, (a, factors) in sorted((int(s), v) for s, v in data['lucas'].items()):
    assert n > 2 and n not in proved and 1 < a < n
    assert all(q in proved and k > 0 for q, k in factors)
    assert len({q for q, _ in factors}) == len(factors)
    assert prod(q**k for q, k in factors) == n-1
    assert pow(a, n-1, n) == 1
    assert all(gcd(pow(a, (n-1)//q, n)-1, n) == 1 for q, _ in factors)
    proved.add(n)
print('Proved primes including 2:', len(proved))
print('Largest proved prime:', max(proved))

def divides(d, source, x):
    return (pow(3, d, x) == x-1 if not source else (1+source) % x == 0)

domain = set(range(9, 238, 2))
excluded = set()
for d, edges, p, u, v in data['exclusions']:
    assert d in domain
    labels = {0}
    for source, q in edges:
        assert source in labels and q > 3 and q in proved and divides(d, source, q)
        labels.add(q)
    assert u in labels and v in labels and p > 3 and p in proved
    assert divides(d, u, p) and divides(d, v, p)
    if u == v:
        assert divides(d, u, p*p)
    excluded.update(e for e in domain if e % (2*d) == d)
print('Collision bases:', len(data['exclusions']))
print('Odd exponents excluded in [9,237]:', len(excluded), 'of', len(domain))

def only_above_three(n):
    for p in (2, 3):
        while n % p == 0:
            n //= p
    return n

assert domain - excluded == {11, 13, 19} == set(map(int, data['forced']))
for e in sorted(domain - excluded):
    vertices = data['forced'][str(e)]
    assert vertices == sorted(set(vertices))
    assert all(p in proved and p > 3 for p in vertices)
    # The residual is the product of the pending factors above three.
    residual = only_above_three(3**e+1)
    for p in reversed(vertices):
        assert residual % p == 0
        residual = residual//p * only_above_three(p+1)
    assert residual == 1
    assert prod(vertices) == only_above_three(3**e+1) * prod(
        only_above_three(p+1) for p in vertices)
    cost = 0
    for p in vertices:
        n = p+1
        while n % 3 == 0:
            cost += 1
            n //= 3
    print('e =', e, 'closure', vertices, 'suppliers', [p for p in vertices if p%3==2],
          'cost', cost)
