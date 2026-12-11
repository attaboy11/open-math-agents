"""Ordered verification of the tests from eight.py, Python 3.10+."""
from eight import supplier_sets,assignments,M,C,g,value
from math import prod
from functools import cache
from itertools import combinations
if not __debug__: raise RuntimeError('Enable assertions')

@cache
def possible(p):
    return (p%3==1 and p not in (7,41) and p>3
            and all(p==b or pow(b,p-1,p)==1 for b in (2,3,5,7)))

def close(starts):
    have,used=set(),set()
    todo=list(starts)
    while todo:
        q=todo.pop()
        if q in have:continue
        if q in (7,41):return
        if q not in starts and (q%3==2 or q in (31,127)):return
        have.add(q)
        remain=q+1
        d=2
        while remain>1:
            while remain%d==0:
                remain//=d
                if d>3:
                    if d in used:return
                    used.add(d);todo.append(d)
            d+=1
    return frozenset(have),tuple(sorted(have-used))

def examine(c,starts,sideD):
    hi = value(c) if sideD else M/value(c)
    lo = hi if sideD else hi/(g(2**64)*g(3**764)*C(3**350-1))
    result=close(starts)
    if result is None:return 0,0
    occ,f=result
    count=0
    maxdepth=0
    # The mandatory closure may include primes above the last newly added vertex.
    def visit(vertices,last,A,B,depth):
        nonlocal count,maxdepth
        count+=1
        if count>100000:raise RuntimeError(('state guard',c,starts,sideD))
        maxdepth=max(maxdepth,depth)
        # du/U and dl/L enclose the upper and lower inverse deficits.
        U=B*hi.numerator
        du=U-A*hi.denominator
        if du<0:return
        L=B*lo.numerator
        dl=L-A*lo.denominator
        assert dl>0,('survives',c,starts,sideD,count,depth)
        assert du>0
        low=max((U-1)//du+1,last+2,6)
        high=2*(len(vertices)+2)*L//dl
        for i in range(len(vertices)+1):
            if prod(vertices[:i])*2>high:break
            for sub in combinations(vertices,i):
                d=prod(sub)
                j=max(1,((low-1)//d).bit_length())
                while (q:=d<<j)<=high:
                    p=q-1
                    if (i or p>127) and p not in occ and possible(p):
                        ff=tuple(sorted((*[x for x in vertices if x not in sub], p)))
                        visit(ff,p,A*q,B*p,depth+1)
                    j+=1
    visit(f,0,prod(p+1 for p in occ),prod(occ),0)
    return count,maxdepth
if __name__=='__main__':
    tests=sorted(assignments(supplier_sets()))
    rows=[examine(*t) for t in tests]
    print('Tests, nodes, maximum depth',len(rows),sum(r[0] for r in rows),max(r[1] for r in rows))
    assert len(rows)==2451
