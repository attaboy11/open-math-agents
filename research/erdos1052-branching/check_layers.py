"""Independent small arithmetic checks for TernaryBranches.lean, using SymPy.
Only binary seeds and the graph obtained from them are tested here.
No example is asserted to satisfy the full H3 product equation.
"""
from math import prod
from sympy import factorint, isprime, divisors
from collections import Counter
import json
if not __debug__:
    raise RuntimeError("Run without -O")
def factors(n):
    f = {int(p): int(k) for p,k in factorint(n).items()}
    assert all(isprime(p) for p in f)
    assert prod(p**k for p,k in f.items()) == n
    return f
def scan(a):
    f = factors(2**a+1)
    if any(p>3 and k>1 for p,k in f.items()):
        return dict(a=a,clean=False)
    fac = factors(a)
    roots = sorted(p for p in f if p>3)
    pays = [p for p in roots if p%3==2 or p%4==3]
    res = [p for p in roots if p%24==1]
    assert sorted(res+pays)==roots
    ix = Counter()
    for p in roots:
        if p%4==3:
            assert p%8==3
            ix[next(d for d in divisors(a) if pow(-2,int(d),p)==1)] += 1
    rad = prod(fac)
    for d in divisors(rad):
        assert (ix[d]+int(d in (1,3)))%2==1
    extra = sum(k-1 for p,k in fac.items() if p%3!=1)
    floor = 2**len(fac)+extra-1-int(3 in fac)
    assert len(pays)>=floor
    parents={p:0 for p in roots}
    stack=roots[:]
    split=leaf=terminal=0
    while stack:
        p=stack.pop()
        out={q:k for q,k in factors(1+p).items() if q>3}
        if not out:
            terminal+=1
            leaf+=int((p+1)&p==0)
        split+=max(0,len(out)-1)
        for q,k in out.items():
            if k>1 or q in parents:
                return dict(a=a,clean=True,paid=len(pays),floor=floor,residual=len(res),
                    collision=q,source=p,other=p if k>1 else parents[q])
            parents[q]=p
            stack.append(q)
    assert terminal==len(roots)+split
    assert leaf<=terminal
    return dict(a=a,clean=True,paid=len(pays),floor=floor,residual=len(res),
        splits=split,leaves=leaf,terminal=terminal)
rows=[scan(a) for a in range(5,136,2)]
summary=dict(exponents=len(rows),clean=sum(t['clean'] for t in rows),
             collisions=sum('collision' in t for t in rows),
             forests=sum('terminal' in t for t in rows))
print(json.dumps(dict(summary=summary,cases=rows),indent=2))
