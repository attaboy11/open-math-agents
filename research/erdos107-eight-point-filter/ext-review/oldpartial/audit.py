"""Check only the Hall-deficiency witnesses for all labeled, reflected comparisons."""
from itertools import combinations
from pathlib import Path
import gzip,json
import numpy as np

here=Path(__file__).resolve().parent
P=[tuple(map(int,row.split())) for row in (here.parent/'compact.points').read_text().splitlines()]
old={}
r=iter((here/'templates.txt').read_text().splitlines())
for h in r:
    name,num=h.split(); bounds=np.zeros((32,32,2),np.int16);bounds[:,:,1]=30
    for _ in range(int(num)):
        i,j,k,s=map(int,next(r).split())
        for a,b in ((i,j),(j,k),(k,i)):
            if s==1:bounds[a,b,0]+=1;bounds[b,a,1]-=1
            else:bounds[a,b,1]-=1;bounds[b,a,0]+=1
    old[name]=bounds
def directed(drop):
    pts=[t for i,t in enumerate(P) if i!=drop]
    A=np.zeros((32,32),np.int16)
    for i,j,k in combinations(range(32),3):
        (a,b),(c,d),(e,f)=(pts[t] for t in (i,j,k))
        v=(c-a)*(f-b)-(d-b)*(e-a)
        assert v!=0
        for x,y in ((i,j),(j,k),(k,i)):
            if v>0:A[x,y]+=1
            else:A[y,x]+=1
    return A
witness={10,11,12,13,14,15,32}
base={k:directed(k) for k in witness}
weights=np.array([2**i for i in range(32)],dtype=np.int64)
seen=set()
steps=0
with gzip.open(here/'hall-witnesses.gz','rt') as src:
    for line in src:
        kind,*row=line.split()
        if kind=='B':
            k,name,sg=row;k=int(k);sg=int(sg);case=(k,name,sg);assert case not in seen
            A=base[k] if sg==1 else base[k].T
            bounds=old[name];lo=bounds[:,:,0,None,None];hi=bounds[:,:,1,None,None]
            allow=(A>=lo)&(A<=hi)
            allow[:,:,np.arange(32),np.arange(32)]=False
            maps=np.tensordot(allow,weights,axes=([-1],[0])).tolist()
            D=[2**32-1]*32
        elif kind=='R':
            i,u,bits=map(int,row);assert 0<=i<32 and 0<=u<32 and 0<bits<2**32 and (D[i]>>u)&1
            neighbors=0;rc=bits.bit_count()
            while bits:
                v=bits & -bits;j=v.bit_length()-1;bits-=v
                neighbors|=(1<<u) if j==i else (D[j]&maps[i][j][u])
            assert neighbors.bit_count()<rc
            D[i]^=1<<u;steps+=1
        else:
            assert kind=='Q' and not row and 0 in D
            seen.add(case)
assert seen=={(d,n,s) for d in witness for n in old for s in (1,-1)}
print(json.dumps(dict(deletion_count=len(witness),old_partial_templates=len(old),
     global_orientations=2,excluded_cases=len(seen),verified_candidate_eliminations=steps),indent=2))
