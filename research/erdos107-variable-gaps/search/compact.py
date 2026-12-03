"""Try bounded horizontal grids, then certify all 5,456 signs after rounding y."""
from itertools import combinations
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog

here=Path(__file__).parent
P=[tuple(map(int,row.split())) for row in (here/'directed.points').read_text().splitlines()]
n=len(P)
triples=list(combinations(range(n),3))
def sign(P,t):
    (a,b,c)=[P[i] for i in t]
    q=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    return (q>0)-(q<0)
signs=[sign(P,t) for t in triples]
assert all(signs)
left=min(x for x,_ in P); span=max(x for x,_ in P)-left
best=None
for F in [32,40,48,56,64,80,96,112,128,160,192,224,256,320,384,512,640,960,1440,2048,4096,8192,16384,65536,262144,1048576]:
    xs=[((x-left)*F*2+span)//(2*span) for x,_ in P]
    prev=-1
    for index in sorted(range(n),key=lambda i:P[i][0]):
        xs[index]=max(prev+1,xs[index]);prev=xs[index]
    A=np.zeros((len(triples)+2*n,n+1));b=np.zeros(A.shape[0])
    for r,((i,j,k),s) in enumerate(zip(triples,signs)):
        A[r,i]=-s*(xs[k]-xs[j]);A[r,j]=-s*(xs[i]-xs[k]);A[r,k]=-s*(xs[j]-xs[i])
        b[r]=-1-A[r,:].__abs__().sum()/2
    for i in range(n):
        r=len(triples)+2*i
        A[r,i]=1;A[r+1,i]=-1;A[r:r+2,-1]=-1
    bounds=[(None,None)]*n+[(0,None)]
    bounds[0]=(0,0); bounds[31]=(0,0)
    ans=linprog([0]*n+[1],A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not ans.success:continue
    pts=list(zip(xs,[round(v) for v in ans.x[:n]]))
    if [sign(pts,t) for t in triples]!=signs:continue
    cost=max(abs(y) for x,y in pts)
    if best is None or cost*F<best[0]:
        best=(cost*max(xs),max(xs),cost,pts)
if best is None:raise SystemExit("no compact coordinates verified")
_,f,h,p=best
(here/'compact.points').write_text(''.join(f'{x} {y}\n' for x,y in p))
(here/'compact-receipt.json').write_text(json.dumps(dict(x_span=f,max_abs_y=h,matching_triples=len(signs),points=p),indent=2)+'\n')
print(f,h)
