"""Exact interval cover for real exponents, using dyadic bounds on exponential sums."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt
import json
from pathlib import Path

DATA=json.loads(Path(__file__).with_name('two-polygons.json').read_text())
Y=DATA['heights'];S=1<<48

@lru_cache(None)
def power_floor(i,k,t):
    # floor(S*(i/k)^t) via integer square roots for dyadic t.
    m,n=t.numerator,t.denominator
    assert n & (n-1)==0 and 0<i<k
    v=(S**n*i**m)//k**m
    for _ in range(n.bit_length()-1):v=isqrt(v)
    return v

def oriented(labels):
    for a,b,c in combinations(sorted(labels),3):
        yield {a:c-b,b:a-c,c:b-a},(c-b)*Y[a]+(a-c)*Y[b]+(b-a)*Y[c]

def compare(cup,cap):
    # The function below is the numerator of threshold(cap)-threshold(cup).
    for q,a in oriented(cap):
        for r,b in oriented(cup):
            p={k:b*q.get(k,0)-a*r.get(k,0) for k in q.keys()|r.keys()}
            p=sorted((k,w) for k,w in p.items() if k>0 and w)
            if not p:
                yield ((1,0),);continue
            g=gcd(*(w for k,w in p))
            yield tuple((k,w//g) for k,w in p)

cups=[DATA['cup']]
caps=DATA['caps']
assert cups[0]==sorted(cups[0])
assert all(h==[min(h), *sorted(h[1:],reverse=True)] for h in caps)
assert len(Y)==33
assert all(len(h)==len(set(h)) and len(h)>=7 and all(0<=i<33 for i in h) for h in cups+caps)
cases=[list(dict.fromkeys(compare(cups[0],c))) for c in caps]

def lower(poly,lo,hi):
    k,w=poly[-1];step=w*S
    for i,c in poly[:-1]:
        if c>0:
            step+=c*power_floor(i,k,hi)
        else:
            step+=c*(power_floor(i,k,lo)+1)
    return step

covered=[]
def cover(lo,hi):
    assert hi>lo and hi-lo>=F(1,4096),(lo,hi)
    for i,cs in enumerate(cases):
        if all(lower(p,lo,hi)>0 for p in cs):
            covered.append((lo,hi,i));return
    mid=(lo+hi)/2;cover(lo,mid);cover(mid,hi)

for k in range(2,64):cover(F(k),F(k+1))
# Same upper bound for each negative term holds throughout [64,infinity).
for i,cs in enumerate(cases):
    if all(p[-1][1]*S+sum(min(0,c)*(power_floor(j,p[-1][0],F(64))+1) for j,c in p[:-1])>0 for p in cs):
        print('PASS all REAL exponents d>=2 and every real shear coefficient t, including collinear configurations.')
        print(len(covered),'dyadic intervals on [2,64], 1960 comparisons per interval, tail cover cap',caps[i])
        print('intervals per cap',dict(Counter(i for _,_,i in covered)))
        break
else:raise RuntimeError('Failed tail')
