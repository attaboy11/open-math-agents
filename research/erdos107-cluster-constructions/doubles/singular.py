"""Certificate search allowing the line of a doubled center to separate another pair."""
from doubles import Formula, cross, directions, hull, turn
from itertools import combinations, product
from pathlib import Path
import argparse,json


def states(pts,i):
    x,y=pts[i]
    out=[]
    for kind in ('open','boundary'):
        for v in directions(i,pts,kind):
            A=[]
            hit=None
            for j,(xx,yy) in enumerate(pts):
                t=cross(v,(xx-x,yy-y))
                A.append(3 if t>0 else 0)
                if i!=j and t==0:
                    hit=j
            if hit is None:
                out.append(A)
            else:
                for bit in (1,2):
                    B=A.copy()
                    B[hit]=bit
                    out.append(B)
    return out


class FullFormula(Formula):
    def __init__(self,pts):
        self.pts=pts
        self.n=len(pts)
        assert self.n==17 and all(turn(pts[i],pts[j],pts[k]) for i,j,k in combinations(range(self.n),3))
        self.states=[states(pts,i) for i in range(self.n)]
        self.clauses=[]
        self.nv=0
        self.dom=[]
        for states_i in self.states:
            domain=[self.new() for _ in states_i]
            self.dom.append(domain)
            for a,b in combinations(domain,2):
                self.clauses.append([-a,-b])
        self.active=[self.new() for _ in pts]
        for a,dom in zip(self.active,self.dom):
            self.clauses.append([-a]+dom)
            self.clauses.extend([[-x,a] for x in dom])
        self.exposures={}
        self.polygon_counts={k:0 for k in range(4,8)}
        rules=set()
        for k in (7,6,5,4):
            for ids in combinations(range(self.n),k):
                p=hull(ids,pts)
                if len(p)!=k: continue
                self.polygon_counts[k]+=1
                if k==7:
                    rules.add(())
                    continue
                for dup in combinations(range(k),7-k):
                    single=sorted({(q+1)%k for q in dup}.union({(q-1)%k for q in dup})-set(dup))
                    for choice in product((1,2),repeat=len(single)):
                        sel=dict(zip(single,choice))
                        edge=[]
                        for q in dup:
                            a=(q-1)%k
                            b=(q+1)%k
                            edge.append(self.exposure(p[q],p[a],sel.get(a,3),p[b],sel.get(b,3)))
                        rules.add(tuple(sorted(-i for i in edge)))
        self.clauses.extend(map(list, sorted(rules)))

    def exposure(self,i,j,x,k,y):
        def at_side(t,mask,bit):
            return (t & mask)==(mask if bit else 0)
        # For every allowed state, the two neighbors each contribute the one or two
        # selected representatives. Strict support means all those signs agree.
        key=(i,j,x,k,y) if j<k else (i,k,y,j,x)
        if key not in self.exposures:
            a=self.new()
            self.exposures[key]=a
            for h,s in zip(self.dom[i],self.states[i]):
                if any(at_side(s[j],x,b) and at_side(s[k],y,b) for b in (False,True)):
                    self.clauses.append([-h,a])
        return self.exposures[key]


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',type=Path)
    p.add_argument('--selected',default='')
    p.add_argument('--splits',type=int,default=16)
    p.add_argument('--cnf',type=Path)
    p.add_argument('--out',type=Path)
    a=p.parse_args()
    results=[]
    for row in json.loads(a.inputs.read_text()):
        if a.selected not in row['name']: continue
        f=FullFormula(row['points'])
        if a.cnf: f.write(a.cnf,a.splits)
        model=f.solve(a.splits)
        result=dict(name=row['name'],min_splits=a.splits,decision='SAT' if model is not None else 'UNSAT',
                    model=model,polygons=f.polygon_counts,variables=f.nv,clauses=len(f.clauses)+len(f.minimum_splits(a.splits)))
        results.append(result)
        print(result,flush=True)
        if a.out:a.out.write_text(json.dumps(results,indent=1)+'\n')
