"""Check distribution totals against sweep incidence counts and export histograms."""
from pathlib import Path
import json,subprocess,tempfile
from hashlib import sha256
from itertools import combinations

def direct_count(points):
    # All four-point subsets must have a 2+2 affine dependence, which is
    # equivalent to convexity by planar Carathéodory for general-position sets.
    n=len(points);sign={};ext={}
    for i,j,k in combinations(range(n),3):
        (x,y),(u,v),(a,b)=[points[z] for z in (i,j,k)]
        d=(u-x)*(b-y)-(v-y)*(a-x)
        if not d: raise ValueError("test contains collinear triple")
        sign[i,j,k]=(d>0)
    for i,j,k in combinations(range(n),3):
        ext[i,j,k]=sum(1<<l for l in range(k+1,n) if
            sign[j,k,l]+(not sign[i,k,l])+sign[i,j,l]+(not sign[i,j,k])==2)
    def visit(prefix,mask):
        if len(prefix)==6: return mask.bit_count()
        ans=0
        while mask and mask.bit_count()+len(prefix)>=7:
            bit=mask & -mask;v=bit.bit_length()-1;mask^=bit;left=mask
            for a,b in combinations(prefix,2):left &= ext[a,b,v]
            ans+=visit(prefix+(v,),left)
        return ans
    return visit((),(1<<n)-1)
r=Path(__file__).resolve().parent
j=json.loads((r/'receipt.json').read_text())
p=[tuple(map(int,line.split())) for line in (r/'compact.points').read_text().splitlines()]
out={}
with tempfile.TemporaryDirectory() as tmp:
    binary=Path(tmp)/'distribution'
    subprocess.run(['c++','-O3','-std=c++17',str(r/'distribution.cpp'),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
    for i in j['mobile_labels']:
        pts=sorted(q for k,q in enumerate(p) if i!=k)
        queries=[p[i],(-2000,31234),(437,9001)]
        s=subprocess.run([str(binary)],input=''.join(f'{x} {y}\n' for x,y in pts+queries),text=True,capture_output=True,check=True)
        hist={};visits=None;actual=[]
        for line in s.stdout.splitlines():
            a,b=line.split()
            if a=='visits':visits=int(b)
            elif a=='query':actual.append(int(b))
            else:hist[int(a)]=int(b)
        low=j['results'][str(i)]
        if min(hist)!=1 or visits!=low['edge_side_visits'] or sum(hist.values())!=low['distinct_cells']:
            raise RuntimeError((i,min(hist),visits,sum(hist.values())))
        expected=[direct_count(pts+[q]) for q in queries]
        if actual!=expected or expected[0]!=1:raise RuntimeError((i,actual,expected))
        checks=[{'point':q,'convex7':k} for q,k in zip(queries,expected)]
        out[i]={'independent_queries':checks,'histogram':hist,'min_heptagons':min(hist),'max_heptagons':max(hist),'cells_with_one':hist[1],'tested_cells':sum(hist.values())}
        print(i,min(hist),max(hist),hist[1],sum(hist.values()),flush=True)
(r/'distribution.json').write_text(json.dumps({'source_sha256':sha256((r/'distribution.cpp').read_bytes()).hexdigest(),'input_sha256':j['input_sha256'],'results':out},indent=2)+'\n')
