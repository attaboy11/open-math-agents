"""Discover collision paths for 24 <= a <= 110. Verification is separate."""
from pathlib import Path
from sympy import factorint
from functools import cache
from math import gcd
import json

lucas = {}

@cache
def factors(n):
    return {int(p):int(k) for p,k in factorint(n).items()}

def prove(p):
    if p==2 or p in lucas: return
    f=factors(p-1)
    for q in f: prove(q)
    b=next(b for b in range(2,200) if pow(b,p-1,p)==1 and all(gcd(pow(b,(p-1)//q,p)-1,p)==1 for q in f))
    lucas[p]=[b,list(f.items())]

def collision(a):
    sources=[0]
    seen={}
    edges=[]
    while sources:
        u=sources.pop()
        n=2**a if u==0 else u
        for p,k in sorted(factors(n+1).items()):
            if p<=3: continue
            prove(p)
            if k>1: return [a,edges,p,u,u]
            if p in seen: return [a,edges,p,u,seen[p]]
            seen[p]=u
            sources.append(p)
            edges.append([u,p])
    raise ValueError(a)

rows=[collision(a) for a in range(24,111)]
Path('powers.json').write_text(json.dumps({'rows':rows,'lucas':lucas},separators=(',',':'))+'\n')
