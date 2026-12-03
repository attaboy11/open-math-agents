"""Check the capped rational column total after grouping identical lists of conductance ratios."""
import json
from fractions import Fraction as F
from math import comb,factorial
from pathlib import Path
import argparse

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--stem',default='rank32')
a=p.parse_args();prefix=a.stem
ratios={i:F(v,w) for i,v,w in (map(int,s.split()) for s in Path(prefix+'.ratios.tsv').read_text().splitlines())}
mu=F(110523711088219292,110339065093984667)
count=0; demand=F(0); full=0; uncapped=F(0)
for line in Path(prefix+'.groups.tsv').read_text().splitlines():
    multiplicity,v,*codes=map(int,line.split())
    B=sum(ratios[c] for c in codes)
    assert len(codes)==9 and 0<B
    count+=multiplicity
    full+=multiplicity*v
    uncapped+=multiplicity*v*B
    demand+=multiplicity*v*min(1,mu*B)
S=7257600
n=32
def surj(k):
    return sum((-1)**(k-i)*comb(k,i)*i**n for i in range(k+1))
assert count==comb(31,22)
assert full*factorial(n)==S*surj(23)
assert uncapped*factorial(n)==S*surj(24)
assert demand==uncapped
r=json.loads(Path(prefix+'.residual.json').read_text())
eps=F(int(r['coarse_scaled_positive_residual_upper']),r['D']*int(r['scaled_min_conductance_lower']))
lb=F(int(r['scaled_min_factor_lower']),r['D'])-eps
assert lb>F(973,1000)
print('mass equality',demand,'shapes',count,'classes',r['mass_classes'],'edge factor lower bound',float(lb))
Path(prefix+'.verified.json').write_text(json.dumps(dict(n=32,k=23,common_weight_scale=S,cap=str(mu),
    total_scaled_demand=str(demand),total_scaled_supply=str(uncapped),coarse_shapes=count,
    groups=r['mass_classes'],edges=r['incidences'],residual_error_upper_bound=str(eps),
    every_edge_factor_lower_bound=str(lb),every_edge_above_973_over_1000=True),indent=2)+'\n')
