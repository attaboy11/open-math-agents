"""Screen all affine insertions for membership in the earlier two-move neighborhood.

Any common 31-point subconfiguration between a completed drawing and the earlier
33-point drawing has at least 30 points belonging to the fixed 32-point background.
We therefore compare 30-subset invariants before inserting the last point.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import numpy as np

root=Path(__file__).resolve().parent
def signatures(path):
    P=[tuple(map(int,r.split())) for r in path.read_text().splitlines()]
    n=len(P);C4=list(combinations(range(n),4));C5=list(combinations(range(n),5))
    def turn(i,j,k):
        a,b=P[i];c,d=P[j];e,f=P[k];z=(c-a)*(f-b)-(d-b)*(e-a)
        assert z;return z>0
    signs=np.zeros((n,n,n),dtype=np.int8)
    for i,j,k in combinations(range(n),3):signs[i,j,k]=turn(i,j,k)
    def good4(items):
        a,b,c,d=items.T
        return signs[b,c,d]+(1-signs[a,c,d])+signs[a,b,d]+(1-signs[a,b,c])==2
    q4=np.array(C4);q4=q4[good4(q4)]
    q5=np.array(C5);valid=np.ones(len(q5),dtype=bool)
    for subset in combinations(range(5),4):valid&=good4(q5[:,subset])
    q5=q5[valid]
    D=list(combinations(range(n),n-30))
    def after(items):
        # Count convex subsets avoiding the deleted two or three labels.
        singles=np.bincount(items.ravel(),minlength=n)
        pairs=np.zeros(n*n,dtype=int);tri=np.zeros(n**3,dtype=int)
        for a,b in combinations(range(items.shape[1]),2):
            pairs+=np.bincount(items[:,a]*n+items[:,b],minlength=n*n)
        if n-30==3:
            for a,b,c in combinations(range(items.shape[1]),3):
                tri+=np.bincount((items[:,a]*n+items[:,b])*n+items[:,c],minlength=n**3)
        out=[]
        for d in D:
            count=len(items)-sum(int(singles[i]) for i in d)+sum(int(pairs[i*n+j]) for i,j in combinations(d,2))
            if len(d)==3:count-=int(tri[(d[0]*n+d[1])*n+d[2]])
            out.append(count)
        return out
    return list(zip(after(q4),after(q5))), (len(q4),len(q5))
op,_=signatures(root/'comparison-compact.points');counts=Counter(op)
results=[]
for line in (root/'selection.tsv').read_text().splitlines():
    name,h=line.split()
    sub,full=signatures(root/f'core-{name}.points')
    m=sum(counts[t] for t in sub)
    results.append(dict(name=name,convex4=full[0],convex5=full[1],convex6=int(h),compared_30_subsets=len(sub),matching_reference_subset_pairs=m))
doc=dict(reference_30_subsets=len(op),backgrounds=results)
(root/'disjoint.json').write_text(json.dumps(doc,indent=2)+'\n')
print('cases with any match',[(r['name'],r['matching_reference_subset_pairs']) for r in results if r['matching_reference_subset_pairs']])
