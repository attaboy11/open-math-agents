"""Construct valid upper bounds by stitching routes for all largest-disk moves."""
from functools import lru_cache
from itertools import product
import sys
import numpy as np

@lru_cache(None)
def masks(n, a, b, period=2):
    left=min(n,a)
    right=min(n-left,b)
    mid=n-left-right
    result=set()
    for fringe in product('01',repeat=left+right):
        for core in product('01',repeat=min(mid,period)):
            word=fringe[:left]+(core*(mid//max(1,len(core))+1))[:mid]+fringe[left:]
            result.add(''.join(word))
    return sorted(result)

def ports(n,a,b,period):
    words=masks(n,a,b,period)
    groups=[]
    for p in range(4):
        trans=str.maketrans('01',str((p+2)%4)+str((p+3)%4))
        groups.append([w.translate(trans) for w in words])
    return groups

def product_min(a,b):
    # Iterate the linking word to keep peak memory quadratic.
    ans=a[:,0,None]+b[0,None,:]
    for k in range(1,len(b)):
        np.minimum(ans,a[:,k,None]+b[k,None,:],out=ans)
    return ans

def calc(a,b,p,nmax):
    prev=np.array([[0]],dtype=np.int64); old={'':0}; oldports=[['']]*4
    for n in range(1,nmax+1):
        port=ports(n,a,b,p); words=sorted(set(sum(port,[]))); idx={w:i for i,w in enumerate(words)}
        by=[[i for i,w in enumerate(words) if w[-1]==str(k)] for k in range(4)]
        snap=np.array([old[w[:-1]] for w in words]); gates=[np.array([old[w] for w in g]) for g in oldports]
        cur=np.empty((len(words),len(words)),dtype=np.int64)
        for k in range(4):
            row=by[k]; fromi=snap[row]
            cur[np.ix_(row,row)]=prev[np.ix_(fromi,fromi)]
            d=prev[np.ix_(fromi,gates[k])]
            for j in range(1,4):
                q=(k+j)%4; to=by[q]
                last=gates[(k+j-1)%4]
                cur[np.ix_(row,to)]=j+product_min(d,prev[np.ix_(last,snap[to])])
                if j<3:d=product_min(d,prev[np.ix_(last,gates[q])])
        yield n,cur[idx['0'*n],idx['1'*n]],len(words)
        old,oldports,prev=idx,port,cur

def predicted(n):
    v=[0,1,6,15,28,57,98,179,304,521,894,1519]
    while len(v)<=n:v.append(v[-1]+v[-2]+v[-3]-2*v[-5])
    return v
if __name__=='__main__':
    a,b,p,n=map(int,sys.argv[1:])
    v=predicted(n)
    for i,x,l in calc(a,b,p,n):
        print(i,x,int(x)-v[i],l)
