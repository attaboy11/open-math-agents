"""Integer instance of Baek–Balko Definition 13 and Lemma 14, k=7,N=6."""
from fractions import Fraction
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import json
D=Path(__file__).resolve().parent
def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def turn(a,b,c):
    v=det(a,b,c)
    return (v>0)-(v<0)
def hull(points):
    points=sorted(points)
    if len(points)<2:return points
    def half(ps):
        s=[]
        for p in ps:
            while len(s)>1 and det(s[-2],s[-1],p)<=0:s.pop()
            s.append(p)
        return s[:-1]
    return half(points)+half(reversed(points))
def max_chain(ps,sign):
    ps=sorted(ps);score={}
    for i,j in combinations(range(len(ps)),2):
        score[i,j]=max([2]+[score[h,i]+1 for h in range(i) if turn(ps[h],ps[i],ps[j])==sign])
    return max(score.values(),default=len(ps))
def line_height(a,b,x):
    return Fraction(a[1]*(b[0]-a[0])+(x-a[0])*(b[1]-a[1]),b[0]-a[0])
def split_lines(ps):
    by_y=sorted(ps,key=lambda p:p[1]);cuts=[]
    for k in range(1,len(ps)):
        lo,hi=by_y[:k],by_y[k:]
        if max(p[1] for p in lo)>=min(p[1] for p in hi):continue
        x=(all(v[1]>line_height(a,b,v[0]) for a,b in combinations(lo,2) for v in hi)
           and all(v[1]<line_height(a,b,v[0]) for a,b in combinations(hi,2) for v in lo))
        if x:cuts.append(k)
    return cuts

def choose_centers():
    # Increasing x and distinct y. Choose the first six-center set with a
    # triangular hull containing three interior points and no deep-below partition.
    for ys in permutations((0,1,2,4,8,13)):
        p=list(enumerate(ys))
        if not all(det(*t) for t in combinations(p,3)) or len(hull(p))!=3:continue
        if not split_lines(p):return p
    raise ValueError('no center set')
def extremal(a,u):
    if a==2 or u==2:return [0]
    # Left smaller cup capacity, right smaller cap capacity. Raise the
    # right block to make all between-block slopes exceed both incident slopes.
    l=extremal(a,u-1);r=extremal(a-1,u);cut=len(l)
    L=list(enumerate(l));R=list(enumerate(r,cut))
    levels=[Fraction(max(l)-min(r))]
    levels += [line_height(p,q,v[0])-v[1] for p,q in combinations(L,2) for v in R]
    levels += [v[1]-line_height(p,q,v[0]) for p,q in combinations(R,2) for v in L]
    shift=int(max(levels)//1+1)
    ys=l+[v+shift for v in r]
    slope=(ys[-1]-ys[0])//(len(ys)-1)
    return [v-i*slope for i,v in enumerate(ys)]
def build():
    centers=choose_centers()
    profiles=[(7-i,i+2) for i in range(6)]   # cap and cup prohibition; zero-based i
    pre=[extremal(a,u) for a,u in profiles]
    m=1+max([0]+[b-a for y in pre for a,b in zip(y,y[1:])]+[abs(b[1]-a[1]) for a,b in combinations(centers,2)])
    # A quarter turn sends (m*u-v, u) to (u,-m*u+v).
    prepoints=[[(m*u-v,u) for u,v in enumerate(y)] for y in pre]
    def draw(scale):
        return [[(scale*cx+y,scale*cy-x) for x,y in cluster] for (cx,cy),cluster in zip(centers,prepoints)]
    def good(C):
        if len(set(p[0] for row in C for p in row))!=32:return False
        for i,j in permutations(range(6),2):
            if i<j and max(q[0] for q in C[i])>=min(q[0] for q in C[j]):return False
            for a,b in combinations(C[i],2):
                for c in C[j]:
                    if turn(a,b,c)!=(1 if j>i else -1):return False
        for i,j,k in combinations(range(6),3):
            sign=turn(centers[i],centers[j],centers[k])
            if not all(turn(a,b,c)==sign for a in C[i] for b in C[j] for c in C[k]):return False
        return True
    # Initial slope flattening must dominate all center slopes, so increase
    # its magnitude if a pair tube does not become valid at large center scale.
    while not good(draw(1<<20)):
        m*=2
        prepoints=[[(m*u-v,u) for u,v in enumerate(y)] for y in pre]
    scale=1
    while not good(draw(scale)):scale*=2
    clusters=draw(scale);points=sum(clusters,[])
    assert len(points)==32 and [len(q) for q in clusters]==[1,5,10,10,5,1]
    assert all(det(*q)!=0 for q in combinations(points,3))
    for (a,u),q in zip(profiles,prepoints):
        assert max_chain(q,-1)<a and max_chain(q,1)<u
    table={}
    for i,j in combinations(range(6),2):
        S=range(i+1,j)
        table[f'{i},{j}']=max(len(q)+2 for r in range(len(S)+1) for q in combinations(S,r)
               if len(hull([centers[v] for v in (i,*q,j)]))==r+2)
        assert i+(5-j)<=6-table[f'{i},{j}']
    assert all(i+5-i<=6 for i in range(6))
    return points,dict(centers=centers,cluster_sizes=[len(c) for c in clusters],cap_cup_forbidden=profiles,
         actual_max_cap_cup_per_preimage=[[max_chain(q,-1),max_chain(q,1)] for q in prepoints],
         cap_cup_preimages=prepoints,quarter_turn_scale=m,center_scale=scale,endpoint_convex_maxima=table,
         center_hull=hull(centers),center_deep_below_splits=split_lines(centers),clusters=clusters)
if __name__=='__main__':
    p,d=build();(D/'weighted.points').write_text(''.join(f'{x} {y}\n' for x,y in p));(D/'construction.json').write_text(json.dumps(d,indent=2)+'\n')
    print('centers',d['centers'],'scale',d['center_scale'],'tilt',d['quarter_turn_scale'],'profiles',d['actual_max_cap_cup_per_preimage'])
