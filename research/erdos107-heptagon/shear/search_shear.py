"""Search for a general-position 33-point configuration with no convex seven."""
import argparse
import json
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import sys
import time
from random import Random
import z3

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'translation'))
from search import Y, heptagons


def chains(h):
    end = h.index(max(h))
    lower = h[:end+1]
    upper = [h[0], *h[:end:-1], h[end]]
    assert list(lower) == sorted(lower) and list(upper) == sorted(upper)
    return [(a,b,c,1) for a,b,c in zip(lower,lower[1:],lower[2:])] + [
            (a,b,c,-1) for a,b,c in zip(upper,upper[1:],upper[2:])]


def run(degree, seed_d, limit, cap, name, diversify):
    base = Path(__file__).resolve().parent
    t = z3.Reals(' '.join('t'+str(i) for i in range(2,degree+1)))
    solver = z3.SolverFor('QF_LRA')
    start = time.monotonic()
    out = base / (name or f'degree{degree}.json')
    polys = []
    ruled = []
    rounds = 0

    @lru_cache(None)
    def coeff(a,b,c):
        def det(y):
            return (b-a)*(y[c]-y[a]) - (c-a)*(y[b]-y[a])
        row = [det(Y),*(det([i**d for i in range(33)]) for d in range(2,degree+1))]
        common = gcd(*row)
        return [v//common for v in row] if common else row

    @lru_cache(None)
    def form(a,b,c):
        cs=coeff(a,b,c)
        return z3.Sum(*(x*s for x,s in zip(t,cs[1:]) if s),cs[0])

    def add(h):
        h=list(h)
        if h in polys:return
        rule=chains(h)
        assert len(rule)==5
        solver.add(z3.Or(*[(form(a,b,c) < 0 if s==1 else form(a,b,c)>0) for a,b,c,s in rule]))
        polys.append(h)

    def save(status):
        result={'degree':degree,'heights':Y,'witnesses':polys,'excluded_collinearities':ruled,'solver_status':status,'samples':rounds,'time':round(time.monotonic()-start,4)}
        out.with_suffix('.new').write_text(json.dumps(result,separators=(',',':'))+'\n')
        out.with_suffix('.new').replace(out)
        print(degree,status,rounds,len(polys),len(ruled),result['time'],flush=True)

    if seed_d:
        seedpath = base/f'certificate{seed_d}.json'
        if not seedpath.exists():seedpath=base/f'degree{seed_d}.json'
        for h in json.loads(seedpath.read_text())['witnesses']:add(h)
    if out.exists():
        for h in json.loads(out.read_text())['witnesses']:add(h)
    while True:
        if time.monotonic()-start>limit:save('timeout');return
        # Interruption also leaves a set of genuine witnesses valid over this family.
        solver.set(timeout=max(100,int(1000*(limit-time.monotonic()+start))))
        status=solver.check()
        if status!=z3.sat:save(str(status));return
        model=solver.model()
        vals=[model.eval(x,model_completion=True).as_fraction() for x in t]
        den=lcm(*(x.denominator for x in vals))
        p=[int(x*den) for x in vals]
        pts=[(i,y*den+sum(v*i**d for d,v in zip(range(2,degree+1),p))) for i,y in enumerate(Y)]
        hs=heptagons(pts,cap=cap)
        if hs and diversify:
            rng=Random(rounds+1)
            for size in [33,27,22,18,14]:
                subset=sorted(rng.sample(range(33),size))
                if size==33:
                    mapped=[(-pts[i][0],pts[i][1]) for i in subset]
                    for h in heptagons(mapped,cap=cap):
                        cyc=[subset[v] for v in reversed(h)];k=cyc.index(min(cyc));hs.append(cyc[k:]+cyc[:k])
                else:
                    for h in heptagons([pts[i] for i in subset],cap=cap):
                        hs.append([subset[v] for v in h])
        if not hs:
            bad=[(a,b,c) for a,b,c in combinations(range(33),3) if (b-a)*(pts[c][1]-pts[a][1]) == (c-a)*(pts[b][1]-pts[a][1])]
            if not bad:
                (base/f'candidate-{degree}.json').write_text(json.dumps({'t':[str(v) for v in vals],'points':pts}));save('candidate');return
            for a,b,c in bad:
                formbad=(a,b,c)
                if list(formbad) not in ruled:ruled.append(list(formbad));solver.add(form(a,b,c)!=0)
        for h in hs:add(h)
        rounds+=1
        if rounds==1 or rounds%8==0:save('searching')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('d',type=int);p.add_argument('--seed',type=int)
    p.add_argument('--limit',default=90,type=float)
    p.add_argument('--cap',type=int,default=3);p.add_argument('--name');p.add_argument('--diversify',action='store_true')
    args=p.parse_args();run(args.d,args.seed,args.limit,args.cap,args.name,args.diversify)
