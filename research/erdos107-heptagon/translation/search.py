"""Exact two-parameter search for 33 points in general position without a convex seven."""
import argparse
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import z3

Y=[0,-34269,-31003,-29904,-28804,-27703,-26601,-25498,-24429,-23329,-22228,-21131,-20030,-18930,-17819,-16720,-15620,-14519,-15373,-14267,-13162,-12053,-10948,-9842,-8747,-7640,-6534,-5429,-4406,-3300,-2195,-1091,12]
POINTS=list(enumerate(Y))
BLOCKS={'A':[i for i in range(33) if i%2], 'F':[*range(4),*range(13,25)],
        'P':[i for i in range(33) if i%4<2]}


def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def heptagons(pts, cap=10):
    # For every pair of extreme points, find the longest lower/upper chains.
    order=sorted(range(len(pts)),key=pts.__getitem__)
    n=len(order)
    sg=[[[0]*n for _ in range(n)] for _ in range(n)]
    for i,j,k in combinations(range(n),3):
        sg[i][j][k]=det(pts[order[i]],pts[order[j]],pts[order[k]])
    witnesses=[]
    for i in range(n-6):
        pos={};neg={}
        for k in range(i+1,n):
            for j in range(i+1,k):
                lp=ln=(i,j)
                for a in range(i,j):
                    v=sg[a][j][k]
                    if a==i: continue
                    if v>0 and len(pos[a,j])>len(lp):lp=pos[a,j]
                    if v<0 and len(neg[a,j])>len(ln):ln=neg[a,j]
                pos[j,k]=lp+(k,) if len(lp)>2 or sg[i][j][k]>0 else ()
                neg[j,k]=ln+(k,) if len(ln)>2 or sg[i][j][k]<0 else ()
            if k-i<6:continue
            pl=[(i,k)]+[pos[j,k] for j in range(i+1,k) if pos[j,k]]
            nl=[(i,k)]+[neg[j,k] for j in range(i+1,k) if neg[j,k]]
            pl.sort(key=len,reverse=True);nl.sort(key=len,reverse=True)
            for lower in pl:
                for upper in nl:
                    if len(lower)+len(upper)<9:break
                    poly=lower+upper[-2:0:-1]
                    # Any seven vertices of a strictly convex polygon remain convex.
                    for drop in range(min(len(poly)-6,2)):
                        h=tuple(order[v] for v in poly[drop:drop+7]);h=h[h.index(min(h)):]+h[:h.index(min(h))]
                        if h in witnesses:continue
                        assert all(det(pts[a],pts[b],pts[c])>0 for a,b,c in combinations(h,3))
                        witnesses.append(h)
                        if len(witnesses)>=cap:return witnesses
    return witnesses


def primitive(line):
    g=gcd(*line)
    return tuple(t//g for t in line) if g else line


def facets(lines):
    # A strict feasible intersection is full-dimensional. Retain each distinct
    # oriented supporting line whose intersection with the closure has length.
    result=[]
    for a,b,c in lines:
        px,py,den=(-a*c,-b*c,a*a+b*b)
        lo=hi=None
        for d,e,f in lines:
            v=den*(a*e-b*d);w=d*px+e*py+f*den
            if v==0:
                if w<0:break
                continue
            bound=Fraction(-w,v)
            if v>0:lo=bound if lo is None else max(lo,bound)
            else:hi=bound if hi is None else min(hi,bound)
            if lo is not None and hi is not None and lo>=hi:break
        else:result.append((a,b,c))
    return result


def run(name, dest):
    moving=set(BLOCKS[name]); u,v=z3.Reals('u v')
    @lru_cache(None)
    def line(i,j,k):
        a,b,c=(POINTS[t] for t in (i,j,k))
        m,n=(int(t in moving)-int(i in moving) for t in (j,k))
        return primitive((m*(c[1]-a[1])-n*(b[1]-a[1]),
                          n*(b[0]-a[0])-m*(c[0]-a[0]),det(a,b,c)))
    solver=z3.SolverFor('QF_LRA')
    samples=[];witnesses=[];all_facets=[];boundary_removed=0
    output=Path(dest)
    while True:
        status=solver.check()
        if status==z3.unsat:break
        if status!=z3.sat:raise RuntimeError(str(status))
        model=solver.model()
        du,dv=(model.eval(t,model_completion=True).as_fraction() for t in (u,v))
        D=lcm(du.denominator,dv.denominator)
        pts=[(i*D+int(du*D)*int(i in moving),y*D+int(dv*D)*int(i in moving)) for i,y in POINTS]
        hs=heptagons(pts)
        if not hs:
            triples=[(i,j,k) for i,j,k in combinations(range(33),3) if not det(pts[i],pts[j],pts[k])]
            if not triples:
                output.write_text(json.dumps(dict(points=POINTS,moving=sorted(moving),zero=[str(du),str(dv)])))
                print('CANDIDATE',name,du,dv,flush=True)
                return
            for t in triples:
                a,b,c=line(*t)
                if not a and not b:raise ValueError('permanent collinear triple')
                solver.add(a*u+b*v+c!=0)
                boundary_removed+=1
            continue
        for h in hs:
            if h in witnesses:continue
            raw=set(line(*t) for t in combinations(h,3))
            assert all(a*du+b*dv+c>0 for a,b,c in raw)
            fs=facets([(a,b,c) for a,b,c in raw if a or b])
            solver.add(z3.Or(*[a*u+b*v+c<0 for a,b,c in fs]))
            witnesses.append(h);all_facets.append(sorted(fs))
        samples.append([str(du),str(dv)])
        if len(samples)%25==0:print(name,len(samples),len(witnesses),flush=True)
    output.write_text(json.dumps(dict(block=name,points=POINTS,moving=sorted(moving),witnesses=witnesses,
                                     facets=all_facets,samples=samples,discarded_boundary=boundary_removed)))
    print(name,'covered',len(samples),'samples',len(witnesses),'heptagons',flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('name',choices=BLOCKS)
    cli.add_argument('out')
    a=cli.parse_args();run(a.name,a.out)
