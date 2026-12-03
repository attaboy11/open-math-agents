"""Electrical potential for two neighboring ranks of the ordered-partition lattice."""
from itertools import combinations
from math import factorial,prod
import argparse, json
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import LinearOperator,cg


def shapes(n,k):
    cuts=[sum(1<<i for i in c) for c in combinations(range(n-1),k-1)]
    return cuts,{m:t for t,m in enumerate(cuts)}


def weight(n,mask):
    positions=[0]+[i+1 for i in range(n-1) if mask>>i&1]+[n]
    return factorial(n)//prod(factorial(b-a) for a,b in zip(positions,positions[1:]))


def graph(n,k):
    low,index=shapes(n,k)
    up,_=shapes(n,k+1)
    w=np.array([weight(n,m) for m in up],dtype=np.float64)
    v=np.array([weight(n,m) for m in low],dtype=np.float64)
    target=[]
    rows=[]
    coeff=[]
    for i,cut in enumerate(up):
        dest=[index[cut^(1<<j)] for j in range(n-1) if cut>>j&1]
        denom=sum(v[j] for j in dest)
        for j in dest:
            target.append(j);rows.append(i);coeff.append(w[i]*(v[j]/denom))
    C=coo_matrix((coeff,(rows,target)),shape=(len(up),len(low))).tocsr()
    return np.array(low),np.array(up),w,v,C


def solve(n,k,out):
    low,up,w,v,C=graph(n,k)
    L=np.asarray(C.sum(axis=0)).ravel()
    # Gauge off the common nullspace. Find the exact scalar independently later.
    l,r=1.,2.
    while np.minimum(v,r*L).sum()<w.sum():r*=2
    for h in range(70):
        m=(l+r)/2
        if np.minimum(v,m*L).sum()<w.sum():l=m
        else:r=m
    mu=(l+r)/2
    root=np.sqrt(L)
    base=root/np.linalg.norm(root)
    CT=C.transpose().tocsr()
    def mv(g):
        return g-CT@((C@(g/root))/w)/root+base*np.dot(base,g)
    rhs=(L-np.minimum(v,mu*L))/root
    rhs-=base*np.dot(base,rhs)
    N=len(v)
    cnt=[0]
    def cb(g):cnt[0]+=1
    g,info=cg(LinearOperator((N,N),matvec=mv),rhs,rtol=1e-14,atol=1e-14,maxiter=5000,callback=cb)
    q=g/root
    means=C@q/w
    rows,cols=C.nonzero()
    factors=1+means[rows]-q[cols]
    j=int(np.argmin(factors));a=int(rows[j]);b=int(cols[j])
    print('mu',mu,'shape',C.shape,'nnz',C.nnz,'cg',info,cnt,flush=True)
    print('edge range',factors.min(),factors.max(),'q',q.min(),q.max(),'min masks',up[a],low[b], 'count-negative',np.sum(factors<0),flush=True)

    import gzip
    D=2**48
    data=dict(n=n,k=k,cap='260328214468/258301092943',denominator=D,
              numerators=[int(round(x*D)) for x in q])
    Path(out).write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',default='reproduced-voltage21.json.gz')
    args=ap.parse_args()
    solve(21,15,args.out)
