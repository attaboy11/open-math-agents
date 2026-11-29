"""Regenerate exact linear constraints and verify a polynomial-height cover.

The duplicate-free cyclic order of each witness has increasing lower and
decreasing upper chains. For increasing x, strict turns place the entire
lower chain below its chord, and the entire upper chain above. Thus the
five consecutive internal turns characterize each listed convex seven.
With --all-triples every cyclic triple is tested directly instead.
"""
import argparse
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def linear_constraints(poly, n, heights, all_triples):
    assert len(set(poly)) == len(poly) == 7 and poly[0]==min(poly)
    hi = poly.index(max(poly))
    low = poly[:hi+1]
    up = [poly[0], *reversed(poly[hi+1:]), poly[hi]]
    assert low==sorted(low) and up==sorted(up)
    triples = list(combinations(poly,3)) if all_triples else (
        list(zip(low,low[1:],low[2:])) + [(c,b,a) for a,b,c in zip(up,up[1:],up[2:])])
    for a,b,c in triples:
        # Twice the signed area for (i, Y_i+sum_j t_j i^j).
        def area(ya,yb,yc):
            return (a-c)*(yb-yc) - (b-c)*(ya-yc)
        coeff=[area(heights[a],heights[b],heights[c])]
        coeff.extend(area(a**j,b**j,c**j) for j in range(2,n+1))
        yield coeff


def main():
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path)
    p.add_argument('--core',action='store_true')
    p.add_argument('--all-triples',action='store_true')
    p.add_argument('--maxseconds',type=int,default=120)
    a=p.parse_args()
    obj=json.loads(a.input.read_text())
    degree=obj['degree'];Y=obj['heights'];Hs=obj['witnesses']
    assert len(Y)==33 and not obj['excluded_collinearities']
    if a.core:
        import z3 as smt
        solver=smt.SolverFor('QF_LRA');solver.set(timeout=1000*a.maxseconds)
    else:
        import cvc5.pythonic as smt
        solver=smt.SolverFor('QF_LRA');solver.set('tlimit-per',1000*a.maxseconds)
    t=[smt.Real('t'+str(i)) for i in range(2,degree+1)]
    def expr(row):
        assert len(row)==len(t)+1
        # Normalize the absolute coefficient of t2 to one. X's are distinct.
        den=abs(row[1]); assert den>0
        q=[Fraction(i,den) for i in row]
        return smt.Sum(*[smt.RealVal(str(k))*v for k,v in zip(q[1:],t) if k],smt.RealVal(str(q[0])))
    tags=[]
    for i,h in enumerate(Hs):
        cut=smt.Or(*[expr(c)<0 for c in linear_constraints(h,degree,Y,a.all_triples)])
        if a.core:
            tag=smt.Bool('poly'+str(i));tags.append(tag);solver.add(smt.Implies(tag,cut))
        else:solver.add(cut)
    res=solver.check(*tags)
    print(a.input.name,len(Hs),str(res),'all-triples' if a.all_triples else 'chains',flush=True)
    if res!=smt.unsat:raise SystemExit(1)
    if a.core:
        ix=sorted(int(str(b)[4:]) for b in solver.unsat_core())
        obj['witnesses']=[Hs[i] for i in ix];obj['solver_status']='unsat';out=a.input.parent/('certificate'+str(degree)+'.json')
        out.write_text(json.dumps(obj,separators=(',',':'))+'\n')
        print('core',len(ix),out.name,flush=True)

if __name__=='__main__':main()
