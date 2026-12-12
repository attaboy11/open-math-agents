"""Independent equality check for even and odd pair-aligned type sets."""
from itertools import combinations, product, accumulate
from intervals import pats


def direct(d):
    p=[0,*accumulate(d)]
    n=len(d)
    types=set()
    for m in range(n//2+1):
        for w in range(m,n-m+1):
            if m and p[w]-p[w-m]==p[w+m]-p[w]:
                types.add((m,p[w+m]-p[w-m]))
            if w+m<n and d[w] and p[w]-p[w-m]==p[w+m+1]-p[w+1]:
                types.add((m,p[w+m+1]-p[w-m]))
    return types


def intervals(d):
    p=[i for i,x in enumerate(d) if x]
    signs=[d[i] for i in p]
    gaps=[b-a-1 for a,b in zip([-1]+p,p+[len(d)])]
    types={(m,0) for m in range(1,1+max(gaps)//2)}
    for i in range(len(p)):
        for j in range(i,len(p)):
            z=sum(signs[i:j+1])
            x,y=p[i],p[j]+1
            a,b=x-gaps[i],y+gaps[j+1]
            for w in range(i,j+2):
                if sum(signs[i:w])==sum(signs[w:j+1]):
                    c=a if w==i else p[w-1]+1
                    e=b if w==j+1 else p[w]
                    lo=max((y-x+1)//2,c-x,y-e)
                    hi=min((b-a)//2,e-a,b-c)
                    types.update((m,z) for m in range(lo,hi+1))
                if w<=j and sum(signs[i:w])==sum(signs[w+1:j+1]):
                    lo=max(p[w]-x,p[j]-p[w])
                    hi=min(p[w]-a,b-p[w]-1)
                    types.update((m,z) for m in range(lo,hi+1))
    return types


if __name__=='__main__':
    for r in (3,4,5):
        total=0
        exceptions=0
        for k in range(4,10):
            n=2*k+1
            for positions in combinations(range(n),r):
                for signs in pats(r):
                    d=[0]*n
                    for i,v in zip(positions,signs):
                        d[i]=v
                    t=direct(d)
                    assert t==intervals(d),(d,t,intervals(d))
                    if len(t)<=k:
                        exceptions+=1
                        assert r==4 and d==[1,1]+[0]*(n-4)+[1,1]
                    total+=1
        print(r,total,exceptions,flush=True)
