"""Compare the archived 29-point obstruction to every 29-subset of the 32-point weighted drawing."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import json

here=Path(__file__).resolve().parent
def points(file):return [tuple(map(int,l.split())) for l in (here/file).read_text().splitlines()]
def cache(P):
    n=len(P)
    def orient(a,b,c):
        x,y=P[a];xx,yy=P[b];u,v=P[c]
        d=(xx-x)*(v-y)-(u-x)*(yy-y)
        assert d!=0
        return d>0
    o={t:orient(*t) for t in combinations(range(n),3)}
    q=[(a,b,c,d) for a,b,c,d in combinations(range(n),4)
       if sum((o[b,c,d],not o[a,c,d],o[a,b,d],not o[a,b,c]))==2]
    return q
def convex_indices(P,k):
    good=set(cache(P))
    for t in combinations(range(len(P)),k):
        if all(q in good for q in combinations(t,4)):yield t
def subset_counts(tuples):
    tab=Counter()
    for t in tuples:
        for l in range(5):
            for x in combinations(t,l):tab[x]+=1
    return tab
def avoid_count(tab,excluded):
    return sum((-1)**len(s)*tab[s] for l in range(5) for s in combinations(excluded,l))

source=points('archived29.points');target=points('weighted.points')
assert len(source)==29 and len(target)==32
unresolved=list(combinations(range(32),3))
details=[]
for k in (4,5,6):
    if not unresolved:break
    original=sum(1 for _ in convex_indices(source,k))
    table=subset_counts(convex_indices(target,k))
    inn=len(unresolved)
    unresolved=[E for E in unresolved if avoid_count(table,E)==original]
    details.append(dict(k=k,reference_count=original,entering=inn,matching=len(unresolved)))
data=dict(reference_sha256=sha256((here/'archived29.points').read_bytes()).hexdigest(),
          target_sha256=sha256((here/'weighted.points').read_bytes()).hexdigest(),
          target_subsets=comb(len(target),len(source)),details=details,unresolved_complements=unresolved)
assert data['target_subsets']==details[0]['entering']
(here/'comparison.json').write_text(json.dumps(data,indent=2)+'\n')
print(data)
