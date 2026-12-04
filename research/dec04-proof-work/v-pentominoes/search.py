"""Search square V packings under rotations (and optionally reflection)."""
import json,itertools,sys
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def cells(t):
 i,j,a,b=t
 return {(i+2*a,j+k) for k in range(3)}|{(i+k,j+2*b) for k in range(3)}

def find(n,group,conf,places='free'):
    def orbit(x,rotate,reflect):
        if group=='D':return sorted({x,reflect(x)})
        out=set();v=x
        for _ in range(4 if group[0]=='4' else 2):
            out.add(v)
            if len(group)>1:out.add(reflect(v))
            v=rotate(v)
            if group[0]=='2':v=rotate(v)
        return sorted(out)
    def corbit(x):
        return orbit(x,lambda c:(c[1],n-1-c[0]),lambda c:(c[1],c[0]))
    def torbit(t):
        return orbit(t,lambda a:(a[1],n-3-a[0],a[3],1-a[2]),lambda a:(a[1],a[0],a[3],a[2]))
    board=set(itertools.product(range(n),repeat=2))
    reps={min(corbit(c)) for c in board}
    bycell={x:[] for x in sorted(reps)}; options=[]
    for i,j in itertools.product(range(n-2),repeat=2):
        for a,b in itertools.product(range(2),repeat=2):
            t=(i,j,a,b);g=torbit(t)
            if t!=g[0]:continue
            ink=set.union(*map(cells,g))
            if len(ink)!=5*len(g):continue
            options.append(g)
            for c in ink.intersection(reps):bycell[c].append(len(options))
    corners={(0,0),(0,1),(1,1),(2,1)}
    if places=='K36':corners={(1,1),(1,2),(2,5),(4,0)}
    fixed=set().union(*(corbit(c) for c in corners))
    holes=[];top=len(options)
    with Solver(name='cadical195') as sat:
        for c,vs in bycell.items():
            top+=1;hole=top
            if places in ('K','K36'):
                if c in fixed:
                    for v in vs:sat.add_clause([-v])
                    continue
                sat.add_clause(vs)
                for a,b in itertools.combinations(vs,2):sat.add_clause([-a,-b])
                continue
            allow=places=='free' or max(min(c[0],n-1-c[0]),min(c[1],n-1-c[1]))<int(places)
            if allow:
                holes.extend([hole]*len(corbit(c)))
                sat.add_clause(vs+[hole])
            else:sat.add_clause(vs)
            for a,b in itertools.combinations(vs,2):sat.add_clause([-a,-b])
        if not holes and places not in ('K','K36'):return
        if all(len(corbit(c))==len(corbit((0,1))) for c in reps):
            weight=len(corbit((0,1))); holes=sorted(set(holes));cap=16//weight
        else:cap=16
        if len(holes)>cap:
            cs=CardEnc.atmost(holes,cap,top_id=top,encoding=EncType.totalizer)
            for cl in cs.clauses:sat.add_clause(cl)
        sat.conf_budget(conf)
        ok=sat.solve_limited()
        if ok:
            pieces=sorted(t for v in sat.get_model() if 0<v<=len(options) for t in options[v-1])
            assert len(set.union(*map(cells,pieces)))==5*len(pieces) and n*n-5*len(pieces)<=16
            Path(f'sym-{n}-{group}-{places}.json').write_text(json.dumps(pieces)+'\n')
        print(n,group,places,ok,sat.accum_stats()['conflicts'],flush=True)
if __name__=='__main__':
 find(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),sys.argv[4] if len(sys.argv)>4 else 'free')
