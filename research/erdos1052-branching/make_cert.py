"""Build binary branch certificates with SymPy as a search aid only."""
from sympy import factorint
from math import gcd
import json

primes={}
def certify(p):
    if p==2 or p in primes:
        return
    fs={int(r):int(k) for r,k in factorint(p-1).items()}
    rows=[]
    for r,k in fs.items():
        certify(r)
        w=next(b for b in range(2,p) if pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//r,p)-1,p)==1)
        rows.append([r,k,w])
    primes[p]=rows

def find(a):
    sources={0:(2**a+1)}
    edges={}
    queue=[0]
    def ancestry(node):
        if node==0: return []
        return ancestry(edges[node])+[[edges[node],node]]
    while queue:
        u=queue.pop(0)
        for p,k in sorted(factorint(sources[u], limit=(None if a<151 else 400000)).items()):
            p=int(p)
            if p<=3:continue
            from sympy import isprime
            if not isprime(p):continue
            if k>1 or p in edges:
                v=u if k>1 else edges[p]
                path=ancestry(u)+ancestry(v)
                for _,q in path:certify(q)
                certify(p)
                return [a,path,p,u,v]
            edges[p]=u
            queue.append(p)
            sources[p]=p+1
    raise ValueError(a)

cert=[]
for a in range(25,150,2):
    try: cert.append(find(a))
    except ValueError: break
print(json.dumps(dict(exclusions=cert,primes=primes),sort_keys=True,separators=(',',':')))
