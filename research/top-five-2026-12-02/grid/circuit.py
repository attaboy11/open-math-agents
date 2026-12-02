from itertools import combinations,product
import numpy as np,sympy as sp
from pilot import rows
from collections import Counter
n=6;G=rows(range(n));tr=list(combinations(range(n),3))
candidates=[]
for S in combinations(range(len(tr)),4):
 S=list(S);idx=[i for j in S for i in tr[j]]
 if set(Counter(idx).values())!={2}:continue
 b=sp.Matrix(G[S].T).nullspace()
 if len(b)==1 and all(b[0]):
  z=[int(a*sp.ilcm(*[int(i.q)for i in b[0]]))for a in b[0]]
  candidates.append((S,z))
print('circuits',len(candidates),[(i,j) for i,j in candidates],flush=True)
for R in [2,3,4]:
 Y=np.array([(0,*l)for l in product(range(-R,R+1),repeat=n-1)],dtype=int).T
 for rest in sorted(combinations(range(1,12),5),key=lambda r:r[-1]):
  x=(0,*rest)
  A=rows(x);allval=A@Y;gen=np.all(allval!=0,axis=0)
  for S,z in candidates:
   D=np.array(z)[:,None]*allval[S];w=np.where(np.all(D>0,axis=0)&gen)[0]
   if len(w):
    j=min(w,key=lambda j:sum(abs(Y[:,j])));print('witness:',x,Y[:,j].tolist(), [(tr[s],c,allval[s,j])for s,c in zip(S,z)],flush=True);quit()
