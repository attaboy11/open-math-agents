"""Exact independent finite-cover validation using Glucose and CaDiCaL."""
from pathlib import Path
from itertools import combinations,product
from math import prod
from collections import defaultdict
import json,sys
from pysat.solvers import Solver

def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def verify_box(opts,e):
    restricted=dict(e['box'])
    if 'collinear' in e:
        triple=e['collinear']
        assert all(det(*zip(triple,ys))==0 for ys in product(*[[opts[i][k] for k in restricted.get(i,range(len(opts[i])))] for i in triple]))
        return
    h=e['ccw'];assert len(h)==len(set(h))==7 and h[0]==min(h)
    j=h.index(max(h));l=h[:j+1];u=[h[0],*reversed(h[j+1:]),h[j]]
    assert l==sorted(l) and u==sorted(u)
    for chain,sign in [(l,1),(u,-1)]:
        for trip in zip(chain,chain[1:],chain[2:]):
            for ys in product(*[[opts[i][k] for k in restricted.get(i,range(len(opts[i])))] for i in trip]):
                assert sign*det(*zip(trip,ys))>0

def reduce(data,shrink):
    opts=data['options']; n=len(opts);assert n==33
    lits=[];count=0;clauses=[]
    for op in opts:
        assert len(set(op))==len(op)
        row=list(range(count+1,count+len(op)+1));lits.append(row);count+=len(op)
        clauses.append(row)
        clauses.extend([[-a,-b] for a,b in combinations(row,2)])
    records=data.get('records',data.get('clauses')); term=[];encoding=[];seen=set()
    for v in records:
        if 'box' not in v:v=dict(v,box=[[i,[k]] for i,k in v['clause']])
        c=tuple(sorted(lits[i][k] for i,ks in v['box'] for k in range(len(opts[i])) if k not in ks))
        if c in seen:continue
        seen.add(c);term.append(v);encoding.append(c)
    ids=list(range(len(term)))
    if shrink:
        with Solver(name='g4',bootstrap_with=clauses) as s:
            for i,c in enumerate(encoding):s.add_clause([-count-1-i,*c])
            def check(ind):
                if s.solve(assumptions=[count+1+i for i in ind]):return None
                return sorted(k-count-1 for k in s.get_core())
            ids=check(ids)
            if ids is None:return 'open',None
            # Reordered assumptions yield different implication graphs, often
            # dropping redundant cover terms without altering the point choices.
            for _ in range(4):
                new=check(list(reversed(ids)))
                if len(new)==len(ids):break
                ids=new
    for i in ids:verify_box(opts,term[i])
    with Solver(name='cadical195',bootstrap_with=clauses) as s:
        for i in ids:s.add_clause(encoding[i])
        assert not s.solve()
    return {'placements':str(prod(map(len,opts))),'clauses':len(ids),'status':'covered'},[term[i] for i in ids]
if __name__=='__main__':
    d=json.loads(Path(sys.argv[1]).read_text()); res,rows=reduce(d,len(sys.argv)>2)
    print(json.dumps(res),flush=True)
    if len(sys.argv)>2 and rows is not None:
        Path(sys.argv[2]).write_text(json.dumps({'options':d['options'],'records':rows,'verification':res},separators=(',',':'))+'\n')
