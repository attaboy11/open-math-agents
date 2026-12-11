"""Independent ordered-prime enumeration for Erdős 1052 at e=764, costs 0 to 3. Run without -O."""
if not __debug__: raise RuntimeError("Assertions required")
from itertools import combinations
from math import prod
from functools import lru_cache
D=(3**764+1)//82
@lru_cache(maxsize=250000)
def poss(n):
 return n>3 and n not in (7,41) and n%3!=0 and all(n==b or pow(b,n-1,n)==1 for b in [2,3,5,7])
def test(c):
 k=(D//3**c).bit_length()
 A=2**k*3**c
 assert D<A<2*D
 cnt=0
 depth_max=0
 def walk(f,remain,twos,depth):
  nonlocal cnt,depth_max
  cnt+=1
  depth_max=max(depth,depth_max)
  P=prod(f)
  e=P*A-(D*3**(c-remain)<<twos)
  assert e>0
  l=max(6,(f[-1]+2 if f else 0),(P*A+e-1)//e)
  h=2*(len(f)+remain+2)*P*A//e
  for i in range(len(f)+1):
   if prod(f[:i])*2>h:break
   for group in combinations(f,i):
    d=prod(group)
    for s in range(remain+1):
     z=d*3**s
     j=max(1,((l-1)//z).bit_length())
     while z<<j<=h:
      p=(z<<j)-1
      if poss(p):
       new=tuple(x for x in f if x not in group)+(p,)
       walk(new,remain-s,twos+j,depth+1)
      j+=1
  assert cnt<3000000
 walk((),c,0,0)
 print(c,cnt,depth_max,flush=True)
for c in range(4):test(c)
