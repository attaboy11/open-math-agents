from itertools import combinations
from math import comb
from pathlib import Path
import json
import numpy as np

def setup(name):
    P=[tuple(map(int,row.split())) for row in Path(name).read_text().splitlines()]
    def det(t):
        (a,b),(c,d),(e,f)=[P[i] for i in t];return (c-a)*(f-b)-(d-b)*(e-a)
    Q={t:det(t)>0 for t in combinations(range(33),3)}
    fours=[(a,b,c,d) for a,b,c,d in combinations(range(33),4) if sum((Q[b,c,d],not Q[a,c,d],Q[a,b,d],not Q[a,b,c]))==2]
    good=set(fours);fives=[t for t in combinations(range(33),5) if all(q in good for q in combinations(t,4))]
    return np.array(fours),np.array(fives)
idx=np.array([[comb(x,j+1) for x in range(33)] for j in range(5)])
def key(X):
    return sum(idx[j,X[:,j]] for j in range(X.shape[1]))
def degrees(items):
    counts=[np.array([len(items)])]
    for r in range(1,6):
        d=np.zeros(comb(33,r),dtype=np.int64)
        for cols in combinations(range(items.shape[1]),r):
            d+=np.bincount(key(items[:,cols]),minlength=len(d))
        counts.append(d)
    return counts
def removed(E,table):
    out=np.full(len(E),table[0][0],dtype=np.int64)
    for r in range(1,E.shape[1]+1):
        for cols in combinations(range(E.shape[1]),r):
            out+=(-1)**r*table[r][key(E[:,cols])]
    return out
cases=[tuple(map(int,row.split()[1].split(','))) for row in json.load(open('masks.json')) if row.startswith('full')]
O=list(map(degrees,setup('source.points')));N=list(map(degrees,setup('best.points')))
results=[]
for k in (3,4,5):
    E=np.array(list(combinations(range(33),k)));a,b=[removed(E,t) for t in N]
    entries=[]
    for D in cases:
        if len(D)==k:entries.append((list(D),[int(removed(np.array([D]),t)[0]) for t in O]))
    if k==4:entries.append(('earlier walk-1 29-point obstruction',[13793,19470]))
    for D,(i,j) in entries:
        hit=np.flatnonzero((a==i)&(b==j))
        results.append(dict(reference=D,convex4=i,convex5=j,subsets_examined=len(E),invariant_matches=E[hit].tolist()))
print(json.dumps(results,indent=2))
