"""Independent small replay for thin-two.txt using exact Fraction comparisons."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import sys

def replay(L,J):
    ratio=F(3**(J+1))
    while ratio>2: ratio/=2
    queue=[((),L,J,F(1),0)]
    seen=0
    deepest=0
    while queue:
        roots,more,left,before,depth=queue.pop()
        seen+=1
        if before>=ratio:
            continue
        deepest=max(deepest,depth)
        delta=1-before/ratio
        for mask in range(0 if more else 1,2**len(roots)):
            children=tuple(v for i,v in enumerate(roots) if mask&(1<<i))
            keep=tuple(v for v in roots if v not in children)
            factor=2*prod(children)
            for h in range(left+1):
                n=factor
                if delta*n>=2*(len(roots)+more):
                    break
                while delta*n<2*(len(roots)+more):
                    q=n-1
                    if (delta*n>1 and q>=5 and q>max(roots,default=3) and
                        q%3 and all(q==b or pow(b,q-1,q)==1 for b in [2,3,5,7])):
                        queue.append((keep+(q,),more-int(not mask),left-h,before*F(n,q),depth+1))
                    n*=2
                factor*=3
    return seen,deepest

if __name__=='__main__':
    path=Path(__file__).parent/'thin-two.txt'
    rows=path.read_text().splitlines()
    if len(rows)!=101: raise ValueError('expected 101 rows')
    for j,line in enumerate(rows):
        actual=[2,j,*replay(2,j)]
        if actual!=list(map(int,line.split())): raise ValueError(actual)
    print('verified every two-leaf search at charges 0 through 100')
