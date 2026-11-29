"""Find a finite interval cover for every integral monomial exponent, with a symbolic tail."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'translation'))
from search import Y,heptagons
from search_shear import chains

@lru_cache(None)
def slope(t):
    a,b,c=t
    return {a:c-b,b:a-c,c:b-a}

@lru_cache(None)
def bias(t):
    return sum(co*Y[k] for k,co in slope(t).items())

@lru_cache(None)
def root(t,d):
    return F(-bias(t),sum(w*k**d for k,w in slope(t).items()))

def interval(h,d):
    lc=[];rc=[]
    for a,b,c,s in chains(h):
        (lc if s>0 else rc).append(root((a,b,c),d))
    lo=max(lc,default=None);hi=min(rc,default=None)
    if hi is not None and lo is not None and hi<=lo:return None
    return lo,hi

def cover(hs,d):
    ranges=[(a,b,h) for h in hs if (r:=interval(h,d)) is not None for a,b in [r]]
    right=None;chosen=[]
    while True:
        opts=[(a,b,h) for a,b,h in ranges if (a is None or (right is not None and a<=right)) and (right is None or b is None or right<b)]
        if not opts:
            starts=[a for a,b,h in ranges if a is not None and (right is None or right<a)]
            return chosen,(right,min(starts,default=None))
        a,b,h=max(opts,key=lambda r:(r[1] is None,r[1],r[2]))
        chosen.append(h);right=b
        if b is None:return chosen,None

def finite(d,hs):
    for _ in range(500):
        chain,gap=cover(hs,d)
        if gap is None:return chain
        a,b=gap
        t=(a+b)/2 if a is not None and b is not None else (a+1 if a is not None else b-1 if b is not None else F(0))
        pts=[(i,y*t.denominator+t.numerator*i**d) for i,y in enumerate(Y)]
        found=heptagons(pts,cap=10)
        if not found:
            for m in [3,5,7,11,19,31]:
                t=(a+(b-a)/m if a is not None and b is not None else a+F(1,m) if a is not None else b-F(1,m) if b is not None else F(m))
                pts=[(i,y*t.denominator+t.numerator*i**d) for i,y in enumerate(Y)]
                found=heptagons(pts,cap=10)
                if found:break
        if not found:raise RuntimeError(('gap',d,str(t)))
        hs.update(map(tuple,found))
    raise RuntimeError('cycle')

def stable_order(hs,d):
    ts=sorted({(a,b,c) for h in hs for a,b,c,s in chains(h)})
    groups={}
    for t in ts:groups.setdefault(root(t,d),[]).append(t)
    order=[t for v in sorted(groups) for t in groups[v]]
    for x,y in zip(order,order[1:]):
        # numerator of r_y - r_x, both denominators strictly positive.
        poly={k:bias(x)*slope(y).get(k,0)-bias(y)*slope(x).get(k,0) for k in set(slope(x)) | set(slope(y))}
        terms=[(k,w) for k,w in sorted(poly.items()) if w and k]
        if not terms:continue
        k,w=terms[-1]
        if w*k**d<=sum(abs(v)*j**d for j,v in terms[:-1]):return False
    return True

def generate():
    hs={tuple(range(7)),(0,6,5,4,3,2,1)}
    store={};uses={}
    for d in range(2,1001):
        c=finite(d,hs)
        ids=[]
        for h in c:
            if h not in store:store[h]=len(store)
            ids.append(store[h])
        uses[d]=ids
        if d%16==0:print('degree',d,len(c),'distinct witnesses',len(store),flush=True)
        if stable_order(c,d):
            out={'heights':Y,'witnesses':list(store),'covers_by_exponent':uses,'stable_from':d}
            Path(__file__).with_name('all-monomial.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
            print('all exponents certified, stable from',d,'distinct witnesses',len(store), 'tail IDs',ids,flush=True)
            return
    raise RuntimeError('no dominance yet')

if __name__=='__main__':generate()
