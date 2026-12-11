"""Ordered verification of the tests from nine.py, Python 3.10+."""
from nine import queries, M, GIANT, value, CUT, possible as valid_label, H, C, P, EPS, g, supplier_sets
from math import prod
from functools import cache
from itertools import combinations
if not __debug__: raise RuntimeError('Enable assertions')

@cache
def possible(p):
    return (p%3!=0 and p not in (7,41) and p>3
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

def examine(c,starts,kind,extra):
    hi = value(c) if kind!="A" else M/value(c)
    lo = hi/GIANT
    result=close(starts)
    if result is None:return 0,0
    occ,f=result
    count=0
    maxdepth=0
    # The mandatory closure may include primes above the last newly added vertex.
    def visit(vertices,last,A,B,depth,charge):
        nonlocal count,maxdepth
        count+=1
        if count>1000000:raise RuntimeError(('state guard',c,starts,kind,extra))
        maxdepth=max(maxdepth,depth)
        # du/U and dl/L enclose the upper and lower inverse deficits.
        U=B*hi.numerator
        du=U-A*hi.denominator
        if du<0:return
        L=B*lo.numerator
        dl=L-A*lo.denominator
        assert dl>0,('survives',c,starts,kind,extra,count,depth)
        assert du>0
        low=max((U-1)//du+1,last+2,6)
        high=2*(len(vertices)+2+bool(charge))*L//dl
        for i in range(len(vertices)+1):
            if prod(vertices[:i])*2>high:break
            for sub in combinations(vertices,i):
                for w in ((0,charge) if charge else (0,)):
                    d=prod(sub)*3**w
                    j=max(1,((low-1)//d).bit_length())
                    while (q:=d<<j)<=high:
                        p=q-1
                        good=(p>CUT) if w else ((i or p>127) and p%3==1)
                        if good and p not in occ and possible(p):
                            ff=tuple(sorted((*[x for x in vertices if x not in sub], p)))
                            visit(ff,p,A*q,B*p,depth+1,charge-w)
                        j+=1
    visit(f,0,prod(p+1 for p in occ),prod(occ),0,extra)
    return count,maxdepth

def verify_sets():
    expected=set(supplier_sets())
    computed=set()
    labels=sorted((p for p in range(5,CUT+1,6) if valid_label(p)),key=H,reverse=True)
    for n in (4,5,6):
        floor=M/(EPS*P*C(CUT)**(6-n))
        def walk(selected,offset,gain):
            left=n-len(selected)
            if gain*prod(map(H,labels[offset:offset+left]))<floor:return
            if not left:
                if any(sum((s+1)%p==0 for s in selected)>1 for p in selected):return
                exact=prod((g(p) if any((s+1)%p==0 for s in selected) else H(p)) for p in selected)
                if exact>=floor:computed.add(tuple(sorted(selected)))
            else:
                for i in range(offset,len(labels)-left+1):
                    p=labels[i]
                    walk(selected+(p,),i+1,gain*H(p))
        walk((),0,1)
    print('Sets from independent order',len(computed))
    assert expected==computed

if __name__=="__main__":
    verify_sets()
    tests=sorted(queries(),key=lambda t:(-t[3],t))
    assert len(tests)==5668
    rows=[examine(*t) for t in tests]
    print("Tests, nodes, maximum depth",len(rows),sum(r[0] for r in rows),max(r[1] for r in rows))
