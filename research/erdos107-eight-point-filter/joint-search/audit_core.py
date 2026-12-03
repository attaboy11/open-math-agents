"""Independently scan equivalent/reversed labeled restrictions and changes in determinant signs."""
from itertools import combinations
from pathlib import Path
import json
from math import comb
H=set([10,11,12,13,14,15,32])
T=list(combinations(range(33),3))
def signs(path):
    p=[tuple(map(int,s.split())) for s in Path(path).read_text().splitlines()]
    a=[]
    for i,j,k in T:
        (x,y),(u,v),(w,z)=[p[n] for n in (i,j,k)];det=(u-x)*(z-y)-(v-y)*(w-x)
        assert det;a.append(det>0)
    return a
base=signs('source.points');new=signs('best.points')
chg={i for i,(s,t) in enumerate(zip(base,new)) if s!=t}
def nmiss(ids):
    ids=set(ids);n=len(ids);c=len(chg&ids);return min(c,n-c)
res={}
for name,row in zip(json.load(open('masks.json')),Path('masks.txt').read_text().splitlines()):
    l,*ids=map(int,row.split());assert len(ids)==l
    res[name]=nmiss(ids)
# Scan all 528 directly, independently of the fast hitting-set algorithm.
pairmiss=[]
for i,j in combinations(range(33),2):
    pairmiss.append(nmiss([idx for idx,t in enumerate(T) if i not in t and j not in t]))
assert not (min(pairmiss)==0 or min(res.values())==0)
print(json.dumps(dict(changed_labeled_triples=len(chg),pair_restrictions=len(pairmiss),
                  minimum_disagreements_any_pair_core=min(pairmiss),mask_disagreements=res),indent=2))
