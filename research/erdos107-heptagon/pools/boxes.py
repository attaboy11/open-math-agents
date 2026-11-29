"""Eliminate a product of allowed height choices with a single polygon witness."""
import ctypes, itertools, json, random, sys, time
from pathlib import Path
import z3
from pool import options_for, det, lib, c_int, c_uint64

def chains(h):
    j=h.index(max(h))
    lower=h[:j+1];upper=[h[0],*reversed(h[j+1:]),h[j]]
    assert lower==sorted(lower) and upper==sorted(upper)
    return [(*triple,s) for chain,s in ((lower,1),(upper,-1)) for triple in zip(chain,chain[1:],chain[2:])]

def valid(opts, allowed, turns):
    for a,b,c,s in turns:
        weights=(c-b,a-c,b-a)
        lower=sum(min(s*w*opts[i][k] for k in allowed[i]) for i,w in zip((a,b,c),weights))
        if lower<=0:return False
    return True

def grow(opts,choice,h):
    turns=chains(h); groups={i:[choice[i]] for i in h}
    assert valid(opts,groups,turns)
    # Admit nearby heights before the farthest, minimizing the number of fixed labels.
    for i in h:
        preferred=sorted(range(len(opts[i])),key=lambda k:abs(opts[i][k]-opts[i][choice[i]]))
        for k in preferred:
            if k==choice[i]:continue
            groups[i].append(k)
            if not valid(opts,groups,turns):groups[i].pop()
    return [[i,sorted(ks)] for i,ks in groups.items() if len(ks)<len(opts[i])]

def search(seed,m,limit):
    opts=options_for(seed,m);n=33;sg=list(itertools.combinations(range(n),3))
    b=[[z3.Bool(f'p{i}_{j}') for j in range(m)] for i in range(n)]
    so=z3.SolverFor('QF_FD');so.set(timeout=8000)
    so.add(*[z3.PbEq([(x,1) for x in row],1) for row in b])
    records=[];seen=set();ts=time.monotonic();it=0
    while time.monotonic()-ts<limit:
        st=so.check()
        if st!=z3.sat:verdict=str(st);break
        it+=1;model=so.model();ch=[next(k for k,x in enumerate(r) if z3.is_true(model.eval(x))) for r in b]
        pts=[(i,opts[i][j]) for i,j in enumerate(ch)];L=(c_uint64*(n*n))();col=[]
        for i,j,k in sg:
            s=det(pts[i],pts[j],pts[k])
            if s==0:col.append((i,j,k));continue
            if s<0:j,k=k,j
            for a,c,d in ((i,j,k),(j,k,i),(k,i,j)):L[a*n+c]|=1<<d
        out=(c_int*(7*48))();count=lib.find_witnesses(L,48,out)
        if not count and not col:
            verdict='candidate';records.append({'coords':pts});break
        raw=[]
        for j in range(count):
            h=list(out[7*j:7*j+7]);g=grow(opts,ch,h);raw.append({'box':g,'ccw':h})
        for h in col[:6]:raw.append({'box':[[i,[ch[i]]] for i in h],'collinear':h})
        for v in raw:
            g=v['box'];key=tuple(sorted((i,tuple(ks)) for i,ks in g))
            if key in seen:continue
            seen.add(key);records.append(v)
            so.add(z3.Or(*[b[i][k] for i,ks in g for k in range(m) if k not in ks]))
    else:verdict='time limit'
    path=Path(__file__).parent/f'boxes-{seed}-{m}.json'
    path.write_text(json.dumps({'options':opts,'verdict':verdict,'records':records,'iterations':it},separators=(',',':')))
    print(seed,m,verdict,it,len(records))
if __name__=='__main__':search(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]))
