"""Test the seven-supplier possibility at e=764 by searching one clean side."""
from itertools import product
from collections import Counter
from supply764 import (Q, M, H, P, C, g, possible, v3, factors,
                       cache, prod, combinations)
from PacketLevels import possible as passes, control, S, ceil

if not __debug__:
    raise RuntimeError('Run without -O.')
CUT = 1000
LARGE = 3**120-1
EPS = g(2**64)*g(3**764)*C(LARGE)
D = (3**764+1)//82
TAIL = 1/(1-Q(8,3*(2**13-2)))

@cache
def value(c):
    """Unique possible D gain if this is below M."""
    return Q(3**c << (D//3**c).bit_length(),D)

@cache
def upper(E):
    return P*prod(g(p) if any((q+1)%p == 0 for q in E)
                  else H(p) for p in E)

def supplier_sets():
    labels = [p for p in range(5,CUT+1,6) if possible(p)]
    top = sorted([H(p) for p in labels]+[C(CUT)]*5,reverse=True)
    assert P*prod(top[:3])*C(CUT)**2*EPS < M
    assert all(v3(p) <= 6 for p in labels)
    answers = []
    def step(E,start,gain):
        n = len(E)
        if n >= 4 and upper(E)*EPS*C(CUT)**(5-n) >= M:
            answers.append(E)
        if n == 5:
            return
        for i in range(start,len(labels)):
            p = labels[i]
            if gain*C(p)**(5-n)*EPS < M:
                break
            step(E+(p,),i+1,gain*H(p))
    step((),0,P)
    return answers

def assignments(sets):
    tests = set()
    for E in sets:
        epsilon = EPS*C(CUT)**(5-len(E))
        for mask in product((False,True),repeat=len(E)):
            X = tuple(p for p,m in zip(E,mask) if m)
            Y = tuple(p for p,m in zip(E,mask) if not m)
            if any((p+1)%q == 0 or (q+1)%p == 0 for p in X for q in Y):
                continue
            known = sum(map(v3,X))
            costs = ([known] if len(E)==5 else range(known,764-sum(map(v3,Y))))
            left = prod(map(g,X))
            right = prod(map(g,Y))
            for c in costs:
                f = value(c)
                if not (left <= f <= upper(X)*epsilon
                        and right <= M/f <= upper(Y)*epsilon):
                    continue
                for i,j in product((0,1,2),repeat=2):
                    x = X+tuple(p for p,z in zip((31,127),(i,j)) if z==0)
                    y = Y+tuple(p for p,z in zip((31,127),(i,j)) if z==1)
                    if not (prod(map(g,x)) <= f <= prod(map(H,x))*TAIL*epsilon
                            and prod(map(g,y)) <= M/f <= prod(map(H,y))*TAIL*epsilon):
                        continue
                    if c == known:
                        tests.add((c,x,True))
                    else:
                        tests.add((c,y,False))
    return tests

def frontier(starts,lo,hi):
    """Enumerate all later uncharged vertices on the selected side."""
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
    if forced_gain > hi:
        return 2
    hi /= forced_gain
    lo /= forced_gain
    states = {(tuple(sorted(occupied-used)),1,1)}
    for m in range(3,80):
        X = 1<<m
        horizon = X<<11
        nxt = set()
        u = 2*X
        while u<horizon and (u-1<=127 or not passes(u-1)):
            u *= 2
        mers = ceil(4*S,u)

        def test(f,a,b):
            # Current gain divided by the forced gain is a/b.
            if a*hi.denominator > b*hi.numerator:
                return
            deficit = S-(S*a*lo.denominator)//(b*lo.numerator)-mers
            if deficit<=0:
                nxt.add((f,a,b))
                return
            best = {p:control(p,0,X,horizon) for p in f}
            if sum(best.values())>=deficit:
                nxt.add((f,a,b))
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
                    val = ceil(control(z,0,X,horizon),j)
                    for p in part:
                        best[p] = max(best[p],val)
            if sum(best.values())>=deficit:
                nxt.add((f,a,b))

        for f,a,b in states:
            choices = []
            def add(pos,d,U):
                if d>X//2:
                    return
                j = ((X//2)//d).bit_length()
                p = (d<<j)-1
                if (U or p>127) and p%3==1 and p not in occupied and passes(p):
                    choices.append((p,frozenset(U)))
                for i in range(pos,len(f)):
                    if f[i]*d>X//2:
                        break
                    add(i+1,d*f[i],U+(f[i],))
            add(0,1,())
            def step(i,free,added,a,b):
                if i==len(choices):
                    test(tuple(sorted(tuple(free)+added)),a,b)
                    return
                p,U = choices[i]
                if U<=free:
                    step(i+1,free-U,added+(p,),a*(1+p),b*p)
                step(i+1,free,added,a,b)
            step(0,frozenset(f),(),a,b)
        if not nxt:
            return m
        if len(nxt)>50000:
            raise RuntimeError('Width guard')
        states = nxt
    raise RuntimeError('Depth guard')

def verify():
    # A supplier of valuation at least 383 in D violates the affine bound.
    R = 3**383
    assert R*(R-2)>2*(1+3**764)
    assert 760-4*6-382 >= 350
    assert 760-5*6 > 382
    sets = supplier_sets()
    print('Supplier sets by size',sorted(Counter(map(len,sets)).items()))
    tests = assignments(sets)
    print('Unique tests by side',sorted(Counter('D' if d else 'A'
                                               for c,s,d in tests).items()))
    levels = Counter()
    for c,starts,sideD in sorted(tests):
        hi = value(c) if sideD else M/value(c)
        lo = hi if sideD else hi/(g(2**1433)*g(3**764)*C(3**350-1))
        levels[frontier(starts,lo,hi)] += 1
    print('Eliminated by level',sorted(levels.items()))
    assert sum(levels.values())==len(tests)
    print('All seven-supplier splits excluded.')

if __name__ == '__main__':
    verify()
