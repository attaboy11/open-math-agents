"""Read the candidate output of scan.cpp and emit useful selections.
Run python3 collect.py < scan.out | gzip -n -9 > regenerated.txt.gz
The independent verification uses wider.py, without this search code.
"""
import sys
from functools import lru_cache
from itertools import combinations
THRESH=65536
isprime=bytearray([1])*(THRESH+1)
isprime[0:2]=[0,0]
for n in range(2,1+int(THRESH**.5)):
    if isprime[n]:
        for j in range(n*n,THRESH+1,n):isprime[j]=0
smallprimes=[i for i in range(THRESH) if isprime[i]]
@lru_cache(100000)
def factors(n):
    assert 1<=n<=2**32
    fs=[]
    for p in smallprimes:
        if p*p>n: break
        while n%p==0:
            fs.append(p)
            n//=p
    if n>1:fs.append(n)
    return tuple(fs)
def prime(n): return factors(n)==(n,)
T=range(1,24,2)

@lru_cache(100000)
def descend(q):
    result={q}
    for r in factors(q+1):
        if r<=3: continue
        f=descend(r)
        if not f or f & result:return frozenset()
        result.update(f)
    return frozenset(result)
tparts={t:{x for q in factors(2**t+1) if q>3 for x in descend(q)} for t in T}
def find_witness(qs,forced):
    if not qs:return []
    for q in qs:
        descendants=descend(q)
        if not descendants or descendants & forced:return [q]
    for q,r in combinations(qs,2):
        if descend(q)&descend(r):return [q,r]
    return []
def roots(line):
    p,*pairs=map(int,line.split())
    assert prime(p) and p>23
    seed={}
    for t,q in zip(pairs[::2],pairs[1::2]):
        if q in seed or not prime(q) or pow(2,t,q)==q-1: continue
        assert q>3 and pow(2,t*p,q)==q-1 and (q-1)%(2*t*p)==0
        seed[q]=t
    used=set()
    excluded=[]
    for t in T:
        if any(t%x==0 for x in excluded):continue
        selected=[q for q,s in seed.items() if t%s==0]
        selected.sort(key=lambda q:(q not in used,q))
        witness=find_witness(selected,tparts[t])
        if witness:
            excluded.append(t)
            used.update(witness)
    if excluded:
        return [p]+[v for q in sorted(used) for v in (seed[q],(q-1)//(2*seed[q]*p))],excluded
    return [],[]

for line in sys.stdin:
    row,exc=roots(line)
    if row:print(*row)
