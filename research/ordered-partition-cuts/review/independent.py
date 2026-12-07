"""Independent exact audit of the textual packed certificate (21,15)."""
from collections import Counter
import gzip, hashlib, json, math, re
from fractions import Fraction as F
from pathlib import Path

src=Path('../root/Packed21.lean').read_text()
origin=Path(__file__).resolve().parents[2] / 'three-targets-dec03/ordered-partitions/voltage21.json.gz'
voltage=json.loads(gzip.decompress(origin.read_bytes()))
def constant(key):return int(re.search(r'^def '+key+r' : Nat := (\w+)',src,re.M)[1],0)
def bank(key):
    blocks=re.findall(r'^def '+key+r'(\d+) : Array Nat := #\[(.*)\]$',src,re.M)
    assert [int(k) for k,_ in blocks]==list(range(32))
    return [int(z,0) for _,line in blocks for z in line.split(',')]
def digit(w,i,k):return (w>>(i*k))%2**k
den=constant('den');mu=F(constant('capNum'),constant('capDen'));scale=constant('scale')
assert mu==F(voltage['cap']) and den==2**36 and voltage['denominator']>0
pop,rank=constant('popWord'),constant('rankWord')
words=[bank('columns'),bank('rows')];assert all(len(w)==1024 for w in words)
for l in range(1024):
 assert digit(pop,l,4)==l.bit_count() and digit(rank,l,8)==sum(i.bit_count()==l.bit_count() for i in range(l))
def weight(m):
 # Scan composition runs from left boundary then evaluate true multinomial directly.
 sizes=[];acc=1
 for j in range(20):
  if m&(1<<j):sizes.append(acc);acc=0
  acc+=1
 sizes.append(acc)
 w=math.factorial(21)//math.prod(math.factorial(z) for z in sizes)
 assert w*60480%math.factorial(21)==0
 return w*60480//math.factorial(21)
def unpack(m,layer):
 h,l=divmod(m,1024); width=(46,75)[layer]
 w=digit(words[layer][h],digit(rank,l,8),width)
 if layer==0:return w%1024,w//1024
 return w%2048,(w>>11)%16384,w>>25
cols={i:unpack(i,0) for i in range(2**20) if i.bit_count()==14}
rows={i:unpack(i,1) for i in range(2**20) if i.bit_count()==15}
assert all(weight(m)==v for m,(v,q) in cols.items())
orig=voltage['numerators']; low=min(orig); od=voltage['denominator']
assert len(cols)==len(orig)
# Comparison sorted by bit-index tuples is independent of the generator's subset enumeration.
for m,y in zip(sorted(cols,key=lambda m:tuple(i for i in range(20) if (m>>i)&1)),orig):
 assert cols[m][1]==((y-low)*den+od//2)//od
frag=Counter();baseline=Counter();load=Counter();wtotal=0;maxe=F(0);minc=None;minpair=None;minfactor=None;ec=0
for m,(w,z,sq) in rows.items():
 assert weight(m)==w
 nbrs=tuple(m-(1<<i) for i in range(20) if (m>>i)&1)
 assert len(nbrs)==15 and len(set(nbrs))==15
 assert z==sum(cols[t][0] for t in nbrs) and sq==sum(cols[t][0]*cols[t][1] for t in nbrs) and scale%z==0
 vv=sorted(cols[t][0] for t in nbrs)
 pair=F(w*vv[0]*vv[1],z*z)
 if minpair is None or pair<minpair:minpair=pair
 mean=F(sq,z*den)
 row_sum=0
 for t in nbrs:
  v,q=cols[t];a=F(w*v,z);fac=1+mean-F(q,den);u=a*fac
  row_sum+=u;ec+=1;baseline[t]+=a;load[t]+=u;frag[t]+=1
  if minc is None or a<minc:minc=a
  if minfactor is None or fac<minfactor:minfactor=fac
 assert row_sum==w
 wtotal+=w
assert all(n==6 for n in frag.values())
U={t:min(F(v),mu*baseline[t]) for t,(v,_) in cols.items()}
res={t:load[t]-U[t] for t in cols}
raw=[v for v in res.values() if v>0]
assert sum(U.values())==wtotal==sum(load.values()) and sum(res.values())==0
assert (max(raw)*len(cols))<F(1,2) and sum(raw)<minc*minfactor
breaks=[F(v,baseline[t]) for t,(v,_) in cols.items()]
assert min(breaks)<mu<max(breaks)
a=max([F(1)]+[j for j in breaks if j<=mu])
Fa=sum(min(v,a*baseline[t]) for t,(v,_) in cols.items());D=sum(baseline[t] for t,(v,_) in cols.items() if a*baseline[t]<v)
assert D>0 and mu==a+(wtotal-Fa)/D
assert minc>=F(3,2) and max(w for w,_,_ in rows.values())<2048
assert F(3000)*max(raw)*len(cols)<1 and max(q for _,q in cols.values())*5<den
assert F(3,2)**2/F(2048)>=F(1,1024)
assert F(1,5)+F(2,3000)/F(1,1024)<1
report=dict(accepted=True,original_denominator=od,rounding_offset=low,mask_counts=[len(cols),len(rows)],edges=ec,coarse_degree=6,fine_degree=15,
 SHA256=hashlib.sha256(src.encode()).hexdigest(),original_gzip_SHA256=hashlib.sha256(origin.read_bytes()).hexdigest(),
 actual_weight_rescaling=str(F(math.factorial(21),60480)),source_mass=wtotal,dyadic=den,mu=str(mu),last_valid_breakpoint=str(a),WminusFa=str(wtotal-Fa),slope=str(D),min_c=str(minc),exact_schur_pair_floor=str(minpair),max_fine_weight=max(w for w,_,_ in rows.values()),uniform_positive_sum_bound=str(max(raw)*len(cols)),sparse_certificate_floor='1/1024',sparse_cost_upper_bound='331/375',
 min_trial_edge_factor=str(minfactor),positive_residual_sum=str(sum(raw)),negative_residual_sum=str(sum(x for x in res.values() if x<0)),max_residual=str(max(raw)),zero_count=sum(x==0 for x in res.values()),positive_count=len(raw),
 exact_factor_lower_bound=str(minfactor-sum(raw)/minc),checked_inequality='max residual x 38760 < 1/2 < min c x min trial edge factor')
print(json.dumps(report,indent=2))
