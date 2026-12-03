"""Exact infinitesimal paired-cluster constraints for seventeen specified centers."""
import argparse
from functools import cmp_to_key
from itertools import combinations
from pathlib import Path
import json


def cross(u,v):
    return u[0]*v[1]-u[1]*v[0]


def turn(a,b,c):
    return cross((b[0]-a[0],b[1]-a[1]),(c[0]-a[0],c[1]-a[1]))


def hull(ids,pts):
    def chain(order):
        a=[]
        for j in order:
            while len(a)>=2 and turn(pts[a[-2]],pts[a[-1]],pts[j])<=0:
                a.pop()
            a.append(j)
        return a
    ordered=sorted(ids,key=pts.__getitem__)
    return chain(ordered)[:-1]+chain(reversed(ordered))[:-1]


def directions(i,pts,kind):
    x,y=pts[i]
    rays=[]
    for j,(a,b) in enumerate(pts):
        if i==j:
            continue
        v=(a-x,b-y)
        if v[1]<0 or (v[1]==0 and v[0]<0):
            v=(-v[0],-v[1])
        rays.append(v)
    rays.sort(key=cmp_to_key(lambda u,v:-cross(u,v)))
    if kind=='boundary':
        return rays
    wrapped=rays[1:]+[(-rays[0][0],-rays[0][1])]
    return [(u[0]+v[0],u[1]+v[1]) for u,v in zip(rays,wrapped)]


class Formula:
    def __init__(self,pts,kind):
        self.pts=pts
        self.n=len(pts)
        assert self.n==17 and all(turn(pts[i],pts[j],pts[k]) for i,j,k in combinations(range(self.n),3))
        self.kind=kind
        self.directions=[directions(i,pts,kind) for i in range(self.n)]
        self.clauses=[]
        self.nv=0
        self.dom=[]
        for rows in self.directions:
            dom=[self.new() for _ in rows]
            self.dom.append(dom)
            for i,j in combinations(dom,2):
                self.clauses.append([-i,-j])
        self.exposures={}
        self.polygon_counts={k:0 for k in range(4,8)}
        # The activation variable in each domain distinguishes a split from a singleton.
        self.active=[self.new() for _ in pts]
        for a,dom in zip(self.active,self.dom):
            self.clauses.append([-a]+dom)
            self.clauses.extend([[-x,a] for x in dom])
        # Every seven-subset of the archived seed is known clean, but check explicitly.
        for k in (7,6,5,4):
            for ids in combinations(range(self.n),k):
                p=hull(ids,pts)
                if len(p)!=k:
                    continue
                self.polygon_counts[k]+=1
                if k==7:
                    self.clauses.append([])
                    continue
                edges=[self.exposure(p[t-1],i,p[(t+1)%k]) for t,i in enumerate(p)]
                self.clauses.extend([[-a for a in s] for s in combinations(edges,7-k)])

    def new(self):
        self.nv+=1
        return self.nv

    def exposure(self,u,i,v):
        key=i,min(u,v),max(u,v)
        if key not in self.exposures:
            a=self.new()
            self.exposures[key]=a
            x,y=self.pts[i]
            before=self.pts[u][0]-x,self.pts[u][1]-y
            after=self.pts[v][0]-x,self.pts[v][1]-y
            for variable,ray in zip(self.dom[i],self.directions[i]):
                # Strict support is certified by the two neighboring rays of the convex cone.
                if cross(ray,before)*cross(ray,after)>0:
                    self.clauses.append([-variable,a])
        return self.exposures[key]

    def minimum_splits(self,s):
        # At most n-s inactive variables, encoded by direct clauses (small thresholds).
        return [list(ids) for ids in combinations(self.active,self.n-s+1)]

    def write(self,file,card):
        clauses=self.clauses+self.minimum_splits(card)
        with open(file,'w') as f:
            print('p cnf',self.nv,len(clauses),file=f)
            for clause in clauses:
                print(*clause,0,file=f)

    def solve(self,card):
        from pysat.solvers import Solver
        with Solver(name='cadical195',bootstrap_with=self.clauses+self.minimum_splits(card)) as solve:
            if not solve.solve():
                return None
            assign=set(solve.get_model())
            return [next((j for j,a in enumerate(dom) if a in assign),None) for dom in self.dom]


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',type=Path)
    p.add_argument('--selected',default='')
    p.add_argument('--kind',choices=['open','boundary'],default='boundary')
    p.add_argument('--splits',type=int,default=16)
    p.add_argument('--cnf',type=Path)
    p.add_argument('--out',type=Path)
    a=p.parse_args()
    results=[]
    for row in json.loads(a.inputs.read_text()):
        if a.selected not in row['name']: continue
        f=Formula(row['points'],a.kind)
        if a.cnf: f.write(a.cnf,a.splits)
        model=f.solve(a.splits)
        entry=dict(name=row['name'],kind=a.kind,min_splits=a.splits,decision='SAT' if model is not None else 'UNSAT',
                   model=model,polygons=f.polygon_counts,variables=f.nv,clauses=len(f.clauses)+len(f.minimum_splits(a.splits)))
        results.append(entry)
        print(row['name'], entry['decision'],f.polygon_counts,flush=True)
        if a.out:a.out.write_text(json.dumps(results,indent=1)+'\n')
