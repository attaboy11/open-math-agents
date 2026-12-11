"""Recheck the extended two-leaf search with explicit numerator/denominator arithmetic.

Use a stack, retaining the unreduced product of all previous abundance factors
rather than the frontier shortcut. Reuse primality results, including possible
pseudoprimes. All decisions are exact integer comparisons.
"""
from math import prod
from pathlib import Path
from functools import lru_cache
@lru_cache(60000)
def keep_candidate(x):
    return x>=5 and x%3!=0 and all(x==b or pow(b,x-1,x)==1 for b in (2,3,5,7))
def replay(J):
    num=3**(J+1)
    denominator=1<<(num.bit_length()-1)
    queue=[((),2,J,denominator,num,0)]
    calls=0
    deepest=0
    while queue:
        available,more,left,upper,bottom,depth=queue.pop()
        calls+=1
        gap=bottom-upper
        if gap<=0:continue
        deepest=max(deepest,depth)
        bound=2*(len(available)+more)*bottom
        for mask in range(0 if more else 1,2**len(available)):
            subset=tuple(v for i,v in enumerate(available) if mask&(1<<i))
            rest=tuple(v for v in available if v not in subset)
            factor=2*prod(subset)
            for charge in range(left+1):
                if gap*factor>=bound:break
                n=factor
                while gap*n<bound:
                    p=n-1
                    if gap*n>bottom and p>max(available,default=3) and keep_candidate(p):
                        queue.append((rest+(p,),more-int(not subset),left-charge,upper*n,bottom*p,depth+1))
                    n*=2
                factor*=3
    return calls,deepest
if __name__=='__main__':
    path=Path(__file__).parent/'two-extended.txt'
    lines=path.read_text().splitlines()
    if len(lines)!=3995: raise ValueError('expected 3995 rows')
    for j,line in enumerate(lines,101):
        actual=[2,j,*replay(j)]
        if actual!=list(map(int,line.split())): raise ValueError(actual)
    print('verified all two-leaf searches at charges 101 through',100+len(lines))
