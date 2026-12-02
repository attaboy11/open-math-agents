from itertools import combinations,product
from functools import lru_cache
from math import gcd
from random import Random
from scipy.optimize import linprog
import numpy as np, sympy as sp
from pathlib import Path

def rows(x):
 out=[]
 for a,b,c in combinations(range(len(x)),3):
  v=[0]*len(x);v[a]=x[c]-x[b];v[b]=x[a]-x[c];v[c]=x[b]-x[a];out.append(v)
 return np.array(out,dtype=int)

@lru_cache(None)
def feasible(signs):
 n=next(n for n in range(3,11) if n*(n-1)*(n-2)//6==len(signs))
 s=np.array(signs);B=rows(range(n))*s[:,None]
 sol=linprog(np.zeros(n),A_ub=-B,b_ub=-np.ones(len(s)),bounds=(None,None),method='highs')
 if sol.success:return True,None
 dual=linprog(np.arange(len(s))*.0001,A_eq=np.vstack((B.T,np.ones(len(s)))),b_eq=[0]*n+[1],bounds=(0,None),method='highs')
 assert dual.success; support=np.where(dual.x>1e-6)[0];v=sp.Matrix(B[support].T).nullspace();assert len(v)==1
 z=[int(a*sp.ilcm(*[int(t.q)for t in v[0]]))for a in v[0]]
 if max(z)<0:z=[-j for j in z]
 assert min(z)>0 and np.all(B[support].T@z==0)
 return False, (support.tolist(),z)

if __name__=='__main__':
 rng=Random(439);order=None
 for n in [5,6,7]:
  for run in range(4000):
   x=[0]
   for i in range(1,n):x.append(x[-1]+rng.choice([1,1,2]))
   y=np.array(rng.choices(range(-4,5),k=n))
   vals=rows(x)@y
   if not np.all(vals):continue
   signs=tuple(np.sign(vals).tolist());f,w=feasible(signs)
   if not f:
    tr=list(combinations(range(n),3));print(n,x,y.tolist(),[(tr[j],signs[j],v)for j,v in zip(*w)],flush=True);break
  else:
   print('none',n,feasible.cache_info(),flush=True);continue
  break
