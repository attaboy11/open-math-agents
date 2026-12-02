"""Finite independent check of the cup, cap and polygon profile after one changed signature entry."""
from itertools import combinations
from functools import cache
from math import comb
import json
@cache
def triples(n):return tuple(combinations(range(n),3))
@cache
def ids(n):return {t:i for i,t in enumerate(triples(n))}
@cache
def joins(n):
    if n < 3:return {0}
    signatures=set()
    for cut in range(1,n):
        def inflated(perm, sig, offset):
            return sum((1<<ids(n)[tuple(j+offset for j in t)]) for e,t in enumerate(triples(perm)) if sig>>e&1)
        a=[inflated(cut,x,0) for x in joins(cut)]
        b=[inflated(n-cut,x,cut) for x in joins(n-cut)]
        masks=[sum(1<<i for i,(x,y,z) in enumerate(triples(n)) if x<cut<=z and (y<cut)==flag) for flag in [False,True]]
        signatures.update(i|j|k for i in a for j in b for k in masks)
    return signatures
def capacity(m,a,b):
    if a+b<=m+1:return comb(a+b-2,a-1)
    return sum(comb(m-1,j) for j in range(m-b,a))
def survey(n):
    allsub=[(len(ts),sum(1<<ids(n)[t] for t in combinations(ts,3)),ts) for r in range(2,n+1) for ts in combinations(range(n),r)]
    packets=[tuple(ids(n)[p] for p in combinations(q,3)) for q in combinations(range(n),4)]
    candidates={s^(1<<e) for s in joins(n) for e in range(len(triples(n)))}
    passing=0;sharp=0
    for s in candidates:
        bad=[]
        for q in packets:
            bits=tuple(s>>i&1 for i in q)
            sw=sum(x!=y for x,y in zip(bits,bits[1:]))
            if sw>1:break
            bad.append(bits[0]!=bits[1] or bits[2]!=bits[3])
        else:
            passing+=1;a=b=m=2;nonconv={q for q,boo in zip(combinations(range(n),4),bad) if boo}
            for size,mask,sub in allsub:
                if s&mask==mask:a=max(a,size)
                if s&mask==0:b=max(b,size)
                if size>m and not any(q in nonconv for q in combinations(sub,4)):m=size
            assert n<=capacity(m,a,b),(n,s,m,a,b,capacity(m,a,b))
            sharp+=n==capacity(m,a,b)
    return dict(n=n,unique_unperturbed=len(joins(n)),one_flip_candidates=len(candidates),one_flip_signotopes=passing,equalities=sharp)
if __name__=='__main__':
    for n in range(3,9):print(json.dumps(survey(n)),flush=True)
