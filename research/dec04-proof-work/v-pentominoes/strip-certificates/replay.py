"""Verify the periodic strip and square bound certificates using only Python 3."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

def pent(tile):
    i,j,a,b=tile
    assert min(i,j)>=0 and a in (0,1) and b in (0,1)
    return {(i+2*a,j+t) for t in range(3)} | {(i+t,j+2*b) for t in range(3)}

def checked_holes(h,w,tiles):
    seen=set()
    for tile in tiles:
        s=pent(tile)
        assert len(s)==5 and all(i<h and j<w for i,j in s)
        assert not seen.intersection(s)
        seen.update(s)
    return h*w-len(seen)

def column(x,left,d,k):
    if x<left:return x
    if x<left+k*d:return left+(x-left)%d
    return x-(k-1)*d

def strip_tiles(strip,k):
    h=strip['height'];left=strip['left'];r=strip['right'];d=strip['period']
    assert k>=1
    w=left+k*d+r
    data=set(map(tuple,strip['tiles']))
    return [(i,j,a,b) for i,j,a,b in product(range(h-2),range(w-2),range(2),range(2))
            if (i,column(j,left,d,k),a,b) in data]

def certify_strip(t):
    h,l,r,d=t['height'],t['left'],t['right'],t['period']
    assert r>=2 and l>=2 and d>=2
    key=set(map(tuple,t['tiles']))
    assert len(key)==len(t['tiles'])
    # The one-period base board also checks both finite end patches.
    assert len(strip_tiles(t,1))==len(key)
    assert checked_holes(h,l+d+r,strip_tiles(t,1))==t['holes']
    # Every cyclic window of the central period is full with multiplicity one.
    cyclic=Counter()
    for i,j,a,b in key:
        if l<=j<l+d:
            for x,y in pent((i,j-l,a,b)):cyclic[x,y%d]+=1
    assert cyclic==Counter({(i,j):1 for i,j in product(range(h),range(d))})
    return t['holes']

def params(t,w):
    l,r,d=t['left'],t['right'],t['period']
    assert (w-l-r)%d==0 and (w-l-r)//d>=1
    return (w-l-r)//d

def translate(ts,u,v):
    return [(i+u,j+v,a,b) for i,j,a,b in ts]

def transpose(ts):
    return [(j,i,b,a) for i,j,a,b in ts]

def main():
    data=json.loads(Path(__file__).with_name('templates.json').read_text());ss=data['strips'];sq=data['squares']
    for t in ss.values():certify_strip(t)
    for w in range(12,18):
        t=ss[f'10x{w%6}'];assert t['period']==6 and t['height']==10 and t['holes']==10;params(t,w)
    t=ss['15x1'];assert t['height']==15 and t['period']==6 and t['holes']==10;params(t,25)
    assert all(checked_holes(r,r,sq[str(r)]) <= 2*r-10 for r in range(12,22))
    # Replay both geometric gluings for representative sizes.
    rows=[]
    for n in [12,17,19,21,22,25,38,97,241]:
        r=12+(n-12)%10;q=(n-r)//10
        st=ss[f'10x{n%6}'];top=strip_tiles(st,params(st,n))
        st=ss[f'10x{r%6}'];left=transpose(strip_tiles(st,params(st,r)))
        tiles=sum((translate(top,10*i,0)+translate(left,10*q,10*i) for i in range(q)),[])
        tiles+=translate(sq[str(r)],10*q,10*q)
        holes=checked_holes(n,n,tiles)
        assert holes<=2*n-10;rows.append((n,holes))
    for m in [0,1,2,4]:
        n=30*m+25
        t=ss['15x1'];big=strip_tiles(t,params(t,n))
        t=ss['10x1'];small=strip_tiles(t,params(t,n))
        tiles=sum((translate(big,15*i,0) for i in range(2*m+1)),[])
        tiles+=translate(small,15*(2*m+1),0)
        assert checked_holes(n,n,tiles)==20*m+20
    print(json.dumps({'all_13_periodic_templates_checked':True,'representative_square_sizes_and_holes':rows,'seed_holes':{i:checked_holes(int(i),int(i),ts) for i,ts in sorted(sq.items())}},indent=2))
if __name__=='__main__':main()
