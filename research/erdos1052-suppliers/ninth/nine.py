"""Additional exact search for eight suppliers at e=764.
Use Python 3.10 or later without optimization. See the accompanying proof.
"""
from bisect import bisect_left, bisect_right
from collections import defaultdict, Counter
from functools import cache
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O.")
sys.path.append(str(Path(__file__).resolve().parent.parent / 'cost764'))
from eight import value, upper, M, TAIL
from supply764 import B, C, g, H, P, prime, possible, factors, v3
from PacketLevels import possible as passes, control, S, ceil

CUT = 500
SCALE = 1 << 65
GIANT = g(2**1433) * g(3**764) * C(3**120-1)**3
EPS = g(2**64) * g(3**764) * C(3**100-1)


def supplier_sets():
    """Sort ordinary suppliers by size and bound unfilled slots by C."""
    labels = [p for p in range(5, CUT+1, 6) if possible(p)]
    top = sorted([H(p) for p in labels]+[C(CUT)]*6, reverse=True)
    assert P*prod(top[:3])*C(CUT)**3*EPS < M
    assert all(v3(p) <= 5 for p in labels)
    out = []

    def step(E, i, gain):
        n = len(E)
        if n >= 4 and gain*EPS*C(CUT)**(6-n) >= M:
            out.append(E)
        if n == 6:
            return
        for j in range(i, len(labels)):
            p = labels[j]
            if gain*C(p)**(6-n)*EPS < M:
                break
            if any((p+1)%r == 0 and any((s+1)%r == 0 for s in E)
                   for r in E):
                continue
            adj = gain*H(p)
            for s in E:
                if (p+1)%s == 0:
                    adj *= g(s)/H(s)
            if adj*EPS*C(p)**(5-n) >= M:
                step(E+(p,), j+1, adj)

    step((), 0, P)
    print("Small supplier sets by size", sorted(Counter(map(len, out)).items()))
    return out


def merge(xs):
    out = []
    for l, r in sorted(xs):
        if not out or l > out[-1][1]:
            out.append((l, r))
        elif r > out[-1][1]:
            out[-1] = (out[-1][0], r)
    return out


def upperq(f):
    return -((-SCALE*f.numerator)//f.denominator)


def lowerq(f):
    return SCALE*f.numerator//f.denominator


def multiply(x, y):
    return merge((l*a//SCALE, -((-r*b)//SCALE)) for l, r in x for a, b in y)


@cache
def path(p):
    """Interval enclosure of all gains on a smallest-child path."""
    k = 2 if p%3 == 1 else 4
    out = []
    while k*p-1 < 50000:
        q = k*p-1
        if (prime(q) and k%7 and k%41 and
                all(r == 2 or r > p for r in factors(k))):
            out.extend(path(q))
        k += 6
    out.append((SCALE, upperq(B(k*p-1))))
    return multiply([(lowerq(g(p)), upperq(g(p)))], out)


@cache
def paths(s):
    if not s:
        return [(SCALE, upperq(TAIL))]
    return multiply(paths(s[:-1]), path(s[-1]))


@cache
def table(s):
    t = paths(s)
    return [a for a, b in t], [b for a, b in t]


def hit(s, l, r):
    ts, us = table(s)
    i = bisect_right(ts, upperq(r))-1
    return i >= 0 and us[i] >= lowerq(l)


@cache
def bounds(s):
    return prod(map(g,s)), prod(map(H,s))*TAIL


def queries():
    """Choose a side to check for each possible count of larger D suppliers."""
    out = set()
    ranks = sorted((value(c), c) for c in range(5,764) if value(c)<M)
    ratios = [v for v,c in ranks]
    for E in supplier_sets():
        n = len(E)
        eps = EPS*C(CUT)**(6-n)
        for mask in product((False,True), repeat=n):
            X = tuple(p for p,m in zip(E,mask) if m)
            Y = tuple(p for p,m in zip(E,mask) if not m)
            if any((p+1)%q == 0 or (q+1)%p == 0 for p in X for q in Y):
                continue
            dx, dy = sum(map(v3,X)), sum(map(v3,Y))
            left = max(prod(map(g,X)), M/(upper(Y)*eps))
            right = min(upper(X)*eps, M/prod(map(g,Y)))
            if left > right:
                continue
            if n == 6 and (dx < 5 or not left <= value(dx) <= right):
                continue
            for i, j in product((0,1,2), repeat=2):
                x = X+tuple(p for p,z in zip((31,127),(i,j)) if z==0)
                y = Y+tuple(p for p,z in zip((31,127),(i,j)) if z==1)
                xl,xh = bounds(x)
                yl,yh = bounds(y)
                l = max(left, xl, M/(yh*eps))
                r = min(right, xh*eps, M/yl)
                if l > r:
                    continue
                if n == 6 and not l <= value(dx) <= r:
                    continue
                cases = ([(value(dx),dx)] if n == 6 else
                         ranks[bisect_left(ratios,l):bisect_right(ratios,r)])
                for f,c in cases:
                    if c < dx or c > 763-dy:
                        continue
                    w = c-dx
                    u = 760-dy-c
                    # No larger D supplier.
                    if w == 0:
                        if not hit(x,f,f) or not hit(y,M/f/eps,M/f):
                            continue
                        if n == 6 and len(y)<len(x):
                            if hit(y,M/f/GIANT,M/f):
                                out.add((c,y,'A',0))
                        else:
                            out.add((c,x,'D',0))
                        continue
                    if n == 6:
                        continue
                    # One larger D supplier. With n=5 the other is huge.
                    if w <= 382:
                        ex = GIANT if w>=120 else C(max(CUT,2*3**w-1))
                        ey = GIANT if n==5 else eps
                        if (f<=xh*ex and M/f<=yh*ey and hit(x,f/ex,f)
                                and hit(y,M/f/ey,M/f)):
                            if n == 5 and len(y)<=len(x)+(w<120):
                                out.add((c,y,'A',0))
                            elif w<120:
                                out.add((c,x,'S',w))
                            else:
                                out.add((c,x,'D',0))
                    if n == 5:
                        # Both larger suppliers in D. Each costs >=353.
                        if (-2<=u<=0 and hit(x,f/GIANT,f)
                                and hit(y,M/f/GIANT,M/f)):
                            if len(x)<len(y):
                                out.add((c,x,'D',0))
                            else:
                                out.add((c,y,'A',0))
                        continue
                    # Two of the three larger suppliers in D.
                    if 2<=w<=764:
                        ex = GIANT if w>=502 else eps
                        ey = (GIANT if u>=120 else
                              C(max(CUT,3**max(0,u)-1))*g(2**64)*g(3**764))
                        if (f<=xh*ex and M/f<=yh*ey and hit(x,f/ex,f)
                                and hit(y,M/f/ey,M/f)):
                            if u>=120 and (w<502 or len(y)<=len(x)):
                                out.add((c,y,'A',0))
                            else:
                                assert w>=502
                                out.add((c,x,'D',0))
                    # All three larger suppliers in D.
                    if -2<=u<=0 and hit(x,f/eps,f) and hit(y,M/f/GIANT,M/f):
                        out.add((c,y,'A',0))
    return out


def frontier(starts,targets,extra):
    """Enumerate all uncharged vertices and at most one further supplier on the selected side."""
    occupied = set()
    used = set()
    def force(p):
        if p in occupied:
            return True
        if p in (7,41) or ((p%3==2 or p in (31,127)) and p not in starts):
            return False
        occupied.add(p)
        for r in factors(p+1):
            if r <= 3:
                continue
            if r in used or not force(r):
                return False
            used.add(r)
        return True
    if not all(force(p) for p in starts):
        return 1
    forced_gain = prod(g(p) for p in occupied)
    table=sorted(t/forced_gain for t in targets)
    if table[-1]<1:
        return 2
    lows=[t/GIANT for t in table]
    states = {(tuple(sorted(occupied-used)),1,1,extra)}
    for m in range(3,80):
        X = 1<<m
        horizon = X<<11
        nxt = set()
        u = 2*X
        while u<horizon and (u-1<=127 or not passes(u-1)):
            u *= 2
        mers = ceil(4*S,u)

        def test(f,a,b,w):
            # Current gain divided by the forced gain is a/b.
            idx=bisect_left(table,Q(a,b))
            if idx>=len(table):
                return
            lo=lows[idx]
            deficit = S-(S*a*lo.denominator)//(b*lo.numerator)-mers
            if w:
                deficit -= control(3**w,0,X,horizon)
            if deficit<=0:
                nxt.add((f,a,b,w))
                return
            def gain(z):
                if w:return max(control(z,1,X,horizon),control(z*3**w,0,X,horizon))
                return control(z,0,X,horizon)
            best = {p:gain(p) for p in f}
            if sum(best.values())>=deficit:
                nxt.add((f,a,b,w))
                return
            # Share the upper bound for each potential chain evenly
            # among the frontier children at the base of that chain.
            for j in range(2,len(f)+1):
                cheap = min(ceil(2*S,X*j),ceil(S,prod(f[:j])*j))
                if all(v>=cheap for v in best.values()):
                    break
                if sum(max(cheap,v) for v in best.values())<deficit:
                    return
                for part in combinations(f,j):
                    z = prod(part)
                    if min(best[p] for p in part)>=ceil(S,z*j):
                        continue
                    val = ceil(gain(z),j)
                    for p in part:
                        best[p] = max(best[p],val)
            if sum(best.values())>=deficit:
                nxt.add((f,a,b,w))

        for f,a,b,w in states:
            choices = []
            def add(pos,d,U):
                if d>X//2:
                    return
                j = ((X//2)//d).bit_length()
                p = (d<<j)-1
                if (U or p>127) and p%3==1 and p not in occupied and passes(p):
                    choices.append((p,frozenset(U),0))
                if w and d*3**w<=X//2:
                    z=d*3**w
                    p=(z<<((X//2)//z).bit_length())-1
                    if p>CUT and p not in occupied and passes(p):
                        choices.append((p,frozenset(U),w))
                for i in range(pos,len(f)):
                    if f[i]*d>X//2:
                        break
                    add(i+1,d*f[i],U+(f[i],))
            add(0,1,())
            def step(i,free,added,a,b,avail):
                if i==len(choices):
                    test(tuple(sorted(tuple(free)+added)),a,b,avail)
                    return
                p,U,t = choices[i]
                if U<=free and t<=avail:
                    step(i+1,free-U,added+(p,),a*(1+p),b*p,avail-t)
                step(i+1,free,added,a,b,avail)
            step(0,frozenset(f),(),a,b,w)
        if not nxt:
            return m
        if len(nxt)>50000:
            raise RuntimeError("Width guard")
        states = nxt
    raise RuntimeError("Depth guard")


def main():
    # Sufficient single-prime bound from the affine ancestor argument.
    r = 3**383
    assert r*(r-2)>2*(1+3**764)
    assert 760-6*5>382
    assert 760-5*5-382>=120
    assert 760-4*5-501>=120
    groups = defaultdict(set)
    jobs = queries()
    print("Query counts",sorted(Counter(k for c,s,k,w in jobs).items()))
    for c,s,k,w in jobs:
        groups[s,w].add(M/value(c) if k=='A' else value(c))
    print("Groups",len(groups))
    stats = Counter()
    for (s,w),targets in sorted(groups.items()):
        stats[frontier(s,targets,w)] += 1
    print("Eliminated by level",sorted(stats.items()))
    assert sum(stats.values()) == len(groups)
    print("All eight-supplier cases excluded.")


if __name__ == '__main__':
    main()
