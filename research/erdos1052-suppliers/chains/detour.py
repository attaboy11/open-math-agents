"""An integer certificate for type-3 rays. Run with python3 detour.py (3.9+)."""
from math import gcd, prod
from heapq import heapify, heappop, heappush

if not __debug__:
    raise RuntimeError("Enable assertions before replaying the certificate")

M = 7 * 11 * 13 * 17 * 19
period = (7, 3, 3)
beta = (73, 1153, 1033)
C = tuple(b*pow(8191, -1, M) % M for b in beta)
valid = [gcd(x, M) == 1 and x%7 != 6 for x in range(M)]
assert len(set(C)) == 3 and all(valid[x] for x in C)
cycle = set()
for i, t in enumerate(period):
    j = (i+1)%3
    x, y = C[i], C[j]
    assert (beta[i] << t)-8191 == beta[j]
    assert ((x << t)-1)%M == y
    assert 3*((t-3)//4)-(y%7-x%7+1) == 0
    cycle.add((x, t))
print("Phase residues", C)

def edges(x, last):
    for a in range(last+1):
        t = 3 + 4*a
        if (x,t) in cycle:
            continue
        y = ((x << t)-1)%M
        if valid[y]:
            d = 3*a-(y%7-x%7+1)
            assert d >= 0
            yield y, t, d

# A return with cost below 27 can only use a<=10, by d>=3a-5.
queue = [(0,x) for x in C]
heapify(queue)
done = set()
while queue:
    cost,x = heappop(queue)
    if x in done:
        continue
    done.add(x)
    for y,t,d in edges(x,10):
        if cost + d < 27:
            assert y not in C
            if y not in done:
                heappush(queue,(cost+d,y))
assert len(done) == 75785
print("Reachable residues below cost 27", len(done))

# Generate a potential, then verify every inequality independently.
# For a>=6, H(x) + t - 16*d <= 236 - 44*a < 0.
H = [0]*M
queue = [x for x in range(M) if valid[x]]
pending = set(queue)
while queue:
    x = queue.pop()
    pending.remove(x)
    for y,t,d in edges(x,5):
        v = H[x]+t-16*d
        if v > H[y]:
            assert v <= 153
            H[y] = v
            if y not in pending:
                queue.append(y)
                pending.add(y)
assert min(H) == 0 and max(H) == 153 and all(H[x] == 0 for x in C)
for x in range(M):
    if valid[x]:
        for y,t,d in edges(x,5):
            assert H[y] >= H[x]+t-16*d
print("Potential range", min(H), max(H))

# First return from zero in each phase certifies a single orbit.
gaps = []
for start in range(3):
    x,i = 0,start
    for length in range(1,3*8191+1):
        x = ((x << period[i])-1) % 8191
        i = (i+1)%3
        if x == 0:
            assert i == (start+1)%3
            gaps.append(length)
            break
assert gaps == [4711,6733,13129] and sum(gaps) == 3*8191
print("Zero-to-zero phase gaps", gaps)

# For a periodic walk starting at phase 0 and residue z, after j steps
# the value is (z-v)/u modulo p. A prime walk above 8191 avoids z=v.
for B in (1000,1800):
    primes = []
    for p in range(3,B+1,2):
        if any(p%q == 0 for q in range(3,p,2)):
            continue
        u,v = 1,0
        hits = set()
        for j in range(B):
            hits.add(v)
            u = u*pow(2, -period[j%3], p)%p
            v = (v+u)%p
        if len(hits)==p-1 and beta[0]*pow(8191,-1,p)%p not in hits:
            primes.append(p)
    bits = prod(primes).bit_length()
    assert (B, len(primes), bits) in ((1000,70,520), (1800,106,870))
    print("Forced primes", B, len(primes), "product bits", bits)

# Adjacent lengths sum to at most (14128/27) times the detour cost.
assert (13127+1801)*27 <= 14128*32
assert 2*13127*27 <= 14128*54
assert 14128 + 54*16//3 < 54*267
