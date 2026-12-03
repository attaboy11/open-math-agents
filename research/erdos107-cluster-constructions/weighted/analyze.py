"""Exact full-plane cell distribution, rational optimum, and convex-subset fingerprints."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from hashlib import sha256
import tempfile,subprocess,json
from construct import D,det,hull
def require(b,m):
    if not b:raise ValueError(m)
def choose(lo,hi):
    if lo is None:return hi.numerator//hi.denominator-1 if hi is not None else 0
    if hi is None:return lo.numerator//lo.denominator+1
    assert lo<hi
    n=lo.numerator//lo.denominator+1
    return n if n<hi else F(lo.numerator+hi.numerator,lo.denominator+hi.denominator)
def witness(P,bits):
    # Each positive-b line gives a lower or upper bound on y. For every
    # lower/upper pair, keep its strict affine inequality in x.
    L=[];U=[]
    lines=[]
    for ((x,y),(u,v)),bit in zip(combinations(P,2),bits,strict=True):
        t=(v-y,x*v-u*y,u-x) # y=(t0*x-t1)/t2
        assert t[2]>0;lines.append(t);(U if bit=='1' else L).append(t)
    lo=hi=None
    for a,b,c in L:
        for d,e,f in U:
            k=a*f-d*c;r=b*f-e*c # k*x < r
            if k==0:assert 0<r
            else:
                bound=F(r,k)
                if k>0:hi=min(hi,bound) if hi is not None else bound
                else:lo=max(lo,bound) if lo is not None else bound
    x=choose(lo,hi)
    ordinate=lambda t:F(t[0]*x-t[1],t[2])
    y=choose(max(map(ordinate,L),default=None),min(map(ordinate,U),default=None))
    x,y=F(x),F(y)
    require(all((y<ordinate(t))==(bit=='1') and y!=ordinate(t) for t,bit in zip(lines,bits)), 'sample cell signs')
    return x,y
def counts(P):
    # Hull size four is independent of the supporting-edge test in the sweep.
    n=len(P);ok={}
    for i,j,k in combinations(range(n),3):
        ok[i,j,k]=sum(1<<a for a in range(k+1,n) if len(hull([P[q] for q in (i,j,k,a)]))==4)
    out=Counter();hepts=[]
    def visit(prefix,allowed):
        out[len(prefix)]+=1
        if len(prefix)==7:
            hepts.append(prefix);return
        while allowed:
            b=allowed&-allowed;allowed^=b;t=b.bit_length()-1;rest=allowed
            for i,j in combinations(prefix,2):rest &= ok[i,j,t]
            visit((*prefix,t),rest)
    visit((),(1<<n)-1)
    return [out[i] for i in range(8)],hepts
def run():
    P=[tuple(map(int,l.split())) for l in (D/'weighted.points').read_text().splitlines()]
    require(all(det(*q)!=0 for q in combinations(P,3)), 'nonuniform')
    require(P==sorted(P), 'point ordering')
    source=(D/'weighted.points').read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        r=Path(tmp);lower=r/'lower';cnt=r/'cnt'
        for exe,src in ((lower,'sweep'),(cnt,'distribution')):
            subprocess.run(['c++','-O3','-std=c++17',str(D/(src+'.cpp')),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        cov=subprocess.run([lower],input=source,capture_output=True,check=True).stdout.decode().splitlines()
        s=subprocess.run([cnt],input=source,capture_output=True,check=True).stdout.decode().splitlines()
    hist={};bits=None;vis=None
    for l in s:
        a,b=l.split()
        if a=='minimum_cell':bits=b
        elif a=='visits':vis=int(b)
        else:hist[int(a)]=int(b)
    cells=None;summary=None;vertices={}
    for l in cov:
        k,*r=l.split()
        if k=='cells':cells=int(r[0])
        elif k=='summary':summary=list(map(int,r))
        elif k=='vertices':vertices[int(r[0])]=int(r[1])
        else:raise ValueError(l)
    require(summary[-1]==1 and sum(hist.values())==cells and vis==summary[1],'arrangement cross-check')
    require(cells==497+sum((k-1)*v for k,v in vertices.items()),'cell multiplicities')
    old,_=counts(P);x,y=witness(P,bits)
    import math
    den=math.lcm(x.denominator,y.denominator);X=int(x*den);Y=int(y*den)
    Q=[(a*den,b*den) for a,b in P]+[(X,Y)]
    require(all(det(*q)!=0 for q in combinations(Q,3)), 'degenerate optimum')
    new,H=counts(Q)
    (D/'weighted33.points').write_text(''.join(f'{a} {b}\n' for a,b in Q))
    require(old[6]==summary[0] and old[7]==0 and new[7]==min(hist),'independent polygon count')
    ref=json.loads((D/'old-fingerprints.json').read_text())
    matches=[item['name'] for item in ref if item['counts']==old[4:8]]
    (D/'histogram.json').write_text(json.dumps(hist,separators=(',',':'))+'\n')
    receipt={'input_sha256':sha256(source).hexdigest(),'fixed_convex_counts_0_through_7':old,'reference_entries':len(ref),'reference_distinct_fingerprints':len({tuple(o['counts']) for o in ref}),'matching_prior_count_vectors':matches,
         'pair_lines':496,'intersection_count_by_multiplicity':vertices,'distinct_cells':cells,'edge_side_probes':vis,
         'min_heptagons':min(hist),'max_heptagons':max(hist),'cells_attaining_min':hist[min(hist)],'cells_at_fewest_counts':dict(sorted(hist.items())[:8]),
         'attaining_sample_xyz':[X,Y,den],'attaining_convex_counts_0_through_7':new,'attaining_heptagon_labels':H,'minimum_cell_bits':bits,'histogram_sha256':sha256((D/'histogram.json').read_bytes()).hexdigest()}
    (D/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print({k:v for k,v in receipt.items() if k not in ('minimum_cell_bits','attaining_heptagon_labels')})
if __name__=='__main__':run()
