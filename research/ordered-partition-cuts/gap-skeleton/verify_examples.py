from math import factorial,prod
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
import json
@lru_cache(maxsize=4096)
def weight(x):return Q(7257600,prod(factorial(y) for y in x))
cap=Q(110523711088219292,110339065093984667)
def evaluate(x):
 ratios=[]
 for k,b in enumerate(x):
  for i in range(1,b):
   fine=x[:k]+(i,b-i)+x[k+1:]
   merges=[fine[:j]+(fine[j]+fine[j+1],)+fine[j+2:] for j in range(len(fine)-1)]
   ratios.append(weight(fine)/sum(weight(z) for z in merges))
 return ratios,min(weight(x),cap*weight(x)*sum(ratios))
def parts(n,k):
 for c in combinations(range(1,n),k-1):
  p=(0,*c,n);yield tuple(v-u for u,v in zip(p,p[1:]))
count=0;total=0
for gaps in parts(14,10):
 coarse=tuple(x for idx,leng in enumerate(gaps) for x in ((1,)*leng+((2,) if idx<9 else ())))
 assert len(coarse)==23 and sum(coarse)==32
 ratios,demand=evaluate(coarse)
 assert ratios==[Q(6,53)]*9 and demand==14175
 total+=demand;count+=1
inn=0
for a,b in parts(22,2):
 ratios,demand=evaluate((1,)*a+(10,)+(1,)*b)
 assert demand==Q(212650620419745841637571864176,123336710424163534712397667495);inn+=1
assert count==715 and total==10135125 and inn==21
print(json.dumps(dict(all_native_separated_compositions=count,all_native_interior_compositions=inn,exact_separated_demand_total=str(total))))
