"""Modular restrictions on p' = 2^t p - 1 with prime p,p' and t = 3 mod 4.
Run on CPython 3.9+ as python3 ray_check.py with no optimization flags.
"""
from math import gcd, prod
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

primes = (7, 11, 13, 17, 19)
M = prod(primes)
T = (3, 7)
assert all(pow(2, 360, q) == 1 for q in primes)
assert 32760 % 360 == 0
assert 32760 % 13 == 32760 % 7 == 0

# A walk with d incoming and d outgoing steps survives d rounds.
vertices = {x for x in range(M) if gcd(x,M) == 1}
assert len(vertices) == 207360
inv = [pow(2**t, -1, M) for t in T]
rounds = 0
while True:
    remain = {x for x in vertices
              if any(((x<<t)-1) % M in vertices for t in T)
              and any((x+1)*k % M in vertices for k in inv)}
    if remain == vertices:
        break
    vertices = remain
    rounds += 1
assert rounds == 116 and len(vertices) == 39
print("M", M, "rounds", rounds, "core", len(vertices))
edges = {x: [(t, ((x<<t)-1) % M) for t in T if ((x<<t)-1) % M in vertices]
         for x in vertices}
assert all(len(v) == 1 for v in edges.values())
assert {v[0][1] for v in edges.values()} == vertices
cycles = Counter()
while edges:
    x = start = min(edges)
    w = []
    while True:
        [(t, x)] = edges.pop(x)
        w.append(t)
        if x == start:
            break
    cycles[min(tuple(w[i:]+w[:i]) for i in range(len(w)))] += 1
assert cycles == Counter([(7,)*i for i in (1,3,8,24)] + [(3,3,7)])
print("cycle words", sorted(cycles))

# Include the phase in the state. From (0,0) a traversal covers all states.
def period_bound(w):
    P = 2**sum(w) - 1
    seen = set()
    x = i = current = longest = 0
    while (x,i) not in seen:
        seen.add((x,i))
        current = current + 1 if x else 0
        longest = max(longest,current)
        x = ((x<<w[i])-1) % P
        i = (i+1) % len(w)
    assert (x,i) == (0,0) and len(seen) == P*len(w)
    print("mod",P,"period",w,"nonzero vertices at most",longest)
    return longest

assert period_bound((7,)) == 126
assert period_bound((7,3,3)) == 13128
print("maximum run bound in shifts", 2*rounds + 13128 - 1)

# The elementary potential argument for the average shift.
# For a >= 2 the left side y-x+1 is at most 5 < 3a.
tight = []
for x in range(1,6):
    for a in (0,1):
        y = ((x << (3+4*a))-1) % 7
        if not y:
            continue
        assert 1 <= y <= 5 and y-x+1 <= 3*a
        if y-x+1 == 3*a:
            tight.append((x,3+4*a,y))
assert tight == [(2,3,1), (3,3,2), (3,7,5), (4,3,3), (5,3,4)]
print("tight edges",tight)
