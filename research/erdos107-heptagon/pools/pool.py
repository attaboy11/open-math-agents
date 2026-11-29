"""Search simultaneously over 33 independent integer-coordinate choices by exact SAT cuts."""
from fractions import Fraction
import argparse,ctypes,itertools,json,math,random,sys,time
from pathlib import Path
import z3
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'translation'))
from search import Y,det
from ctypes import c_uint64,c_int,POINTER
lib=ctypes.CDLL(str(base.parent/'affine/witnesses.so'))
lib.find_witnesses.argtypes=[POINTER(c_uint64),c_int,POINTER(c_int)]

def minimum_mask(choices,options,h):
    # Fixed x-order. A convex polygon's lower & upper chains share both x extrema.
    # Preserve its five consecutive strict turns while freeing as many labels as possible.
    s=list(h);j=s.index(max(s));lower=s[:j+1];upper=[s[0],*reversed(s[j+1:]),s[j]]
    sides=[(*line,d) for chain,d in ((lower,1),(upper,-1)) for line in zip(chain,chain[1:],chain[2:])]
    assert len(sides)==5
    required=set(s)
    def valid():
        for a,b,c,sign in sides:
            # Linear in the heights. Test the minimum by the signs of its coefficients.
            ys=[options[i][choices[i]] if i in required else
                (min(options[i]) if w*sign>0 else max(options[i])) for i,w in ((a,c-b),(b,a-c),(c,b-a))]
            if sign*((c-b)*ys[0]+(a-c)*ys[1]+(b-a)*ys[2])<=0:return False
        return True
    assert valid()
    for i in list(s):
        required.remove(i)
        if not valid():required.add(i)
    return sorted(required)

def solve(options,limit):
    n=33;m=len(options[0]); names=[[z3.Bool('b%d_%d'%(i,k)) for k in range(m)] for i in range(n)]
    so=z3.SolverFor('QF_FD');so.set(timeout=10000)
    so.add(*[z3.PbEq([(x,1) for x in row],1) for row in names])
    clauses=[];candidate=None;bh=list(itertools.combinations(range(n),3))
    start=time.monotonic()
    while time.monotonic()-start<limit:
        st=so.check()
        if st!=z3.sat:return str(st),clauses,candidate
        model=so.model();choice=[next(k for k,x in enumerate(row) if z3.is_true(model.eval(x))) for row in names]
        pts=[(i,options[i][a]) for i,a in enumerate(choice)]
        L=(c_uint64*(n*n))();col=[]
        for i,j,k in bh:
            d=det(pts[i],pts[j],pts[k])
            if d==0:col.append([i,j,k]);continue
            if d<0:j,k=k,j
            for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):L[a*n+b]|=1<<c
        out=(c_int*(7*96))();count=lib.find_witnesses(L,96,out)
        if not count and not col:return 'counterexample',clauses,pts
        cuts=[]
        for t in range(count):
            h=list(out[7*t:7*t+7]);mask=minimum_mask(choice,options,h)
            data=[[i,choice[i]] for i in mask]
            cuts.append((data,{'clause':data,'ccw':h}))
        for h in col[:8]:
            data=[[i,choice[i]] for i in h];cuts.append((data,{'clause':data,'collinear':h}))
        seen=set()
        for data,evidence in cuts:
            key=tuple(map(tuple,data))
            if key in seen:continue
            seen.add(key);so.add(z3.Or(*[z3.Not(names[i][k]) for i,k in data]))
            clauses.append(evidence)
    return 'time limit',clauses,candidate

def options_for(seed,m):
    # Unimodular vertical shear makes random offsets easier to interpret. Subtract
    # 1100*x first: a random integer translation of any column has the same effect.
    r=random.Random(seed)
    out=[]
    for i,y in enumerate(Y):
        ys=[y]
        for k in range(1,m):
            for _ in range(1000):
                radius=(6,37,240,1400,8000)[(i+k+seed)%5]
                t=y+r.randrange(-radius,radius+1)
                if t not in ys:ys.append(t);break
        out.append(ys)
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('seed',type=int);p.add_argument('m',type=int);p.add_argument('--seconds',type=float,default=50)
    args=p.parse_args();opts=options_for(args.seed,args.m)
    verdict,clauses,pts=solve(opts,args.seconds)
    data={'seed':args.seed,'options':opts,'placements':args.m**33,'verdict':verdict,'clauses':clauses,'counterexample':pts}
    path=base/f'pool-{args.seed}-{args.m}.json';path.write_text(json.dumps(data,separators=(',',':')))
    print(path.name,verdict,len(clauses),flush=True)
