"""Build extremal convex-seven-free sets on consecutive vertical lines."""
from functools import lru_cache
from itertools import combinations
import json,random
from pathlib import Path

def merge(left,right,high):
    """Arrange all cross slopes above the two internal families (or below both)."""
    if not high:
        return [-v for v in merge([-v for v in left],[-v for v in right],True)]
    k=len(left)
    # A common integer vertical shift changes each mixed determinant monotonically.
    bound=0
    for a,b in combinations(range(k),2):
        for j,y in enumerate(right,k):
            bound=max(bound,left[a]-y+(left[b]-left[a])*(j-a)//(b-a)+1)
    for a,b in combinations(range(len(right)),2):
        for i,y in enumerate(left):
            bound=max(bound,y-right[a]+(right[b]-right[a])*(k+a-i)//(b-a)+1)
    heights=left+[bound+y for y in right]
    slope=round((heights[-1]-heights[0])/(len(heights)-1))
    return [y-slope*i for i,y in enumerate(heights)]

@lru_cache(None)
def shapes(n):
    if n==1:return {(1,1):[]}
    out={}
    for k in range(1,n):
        for cupL,capL in shapes(k):
            for cupR,capR in shapes(n-k):
                for high in (False,True):
                    if high:
                        cup,cap=max(cupL+1,cupR),max(capL,capR+1)
                        crossing=cupL+capR
                    else:
                        cup,cap=max(cupL,cupR+1),max(capL+1,capR)
                        crossing=capL+cupR
                    if max(cup,cap,crossing)<=6:
                        out.setdefault((cup,cap),[]).append((k,(cupL,capL),(cupR,capR),high))
    return out
def draw(n,key,r):
    if n==1:return [0]
    k,l,rr,hi=r.choice(shapes(n)[key])
    return merge(draw(k,l,r),draw(n-k,rr,r),hi)
def fingerprint(ys):
    return sum((b-a)*(ys[c]-ys[a])>(c-a)*(ys[b]-ys[a]) for a,b,c in combinations(range(len(ys)),3))
if __name__=='__main__':
    print('32 shape signatures',list(shapes(32)),flush=True)
    seeds=[]
    for i in range(8):
        rng=random.Random(107032+i)
        y=draw(32,rng.choice(sorted(shapes(32))),rng)
        assert max(map(abs,y))<10**8
        seeds.append({'name':'tree-'+str(i+1),'heights':y})
        print(i,min(y),max(y),fingerprint(y))
    Path('tree-seeds.json').write_text(json.dumps({'seeds':seeds},indent=2)+'\n')
