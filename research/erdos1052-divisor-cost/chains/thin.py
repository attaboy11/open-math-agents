"""Finite integer certificate rerun for infinite prime forests with boundedly many leaves.
The initial vertices, subsequent heights, and branching patterns are unrestricted.
"""
from math import prod
from itertools import combinations
from functools import lru_cache
from collections import Counter
import sys

@lru_cache(100000)
def possible(n):
    return n>=5 and n%2 and n%3 and all(n==b or pow(b,n-1,n)==1 for b in (2,3,5,7))

def exclude(J,L,limit=1000000):
    Three=[3**s for s in range(J+2)]
    stats=Counter()
    # unique level with F in (1,2) 
    initial=1 << (Three[J+1].bit_length()-1)
    def step(f,leaf,h,b,depth):
        if depth>120 or stats['calls']>=limit:
            raise OverflowError((f,leaf,h,b,depth))
        stats['calls']+=1
        A=Three[h+1]*prod(f)
        E=A-b
        if E<=0:return
        stats['max']=max(stats['max'],depth)
        C=len(f)+leaf
        zlo=max((f[-1]+1 if f else 5),A//E)
        zhi=(2*C*A-1)//E-1
        if zhi<zlo: return
        for m in range(0 if leaf else 1,len(f)+1):
            for group in combinations(f,m):
                d=prod(group)
                for s in range(h+1):
                    M=d*Three[s]
                    if 2*M>zhi+1: break
                    t=max(1,(zlo//M).bit_length())
                    while (M<<t)<=zhi+1:
                        z=(M<<t)-1
                        if possible(z):
                            nxt=tuple(x for x in f if x not in group)+(z,)
                            step(nxt,leaf-(m==0),h-s,b<<t,depth+1)
                        t+=1
    step((),L,J,initial,0)
    return stats['calls'],stats['max']

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use unoptimized Python')
    L,J0,J1=map(int,sys.argv[1:])
    for j in range(J0,J1+1):
        try:
            print(L,j,*exclude(j,L),flush=True)
        except OverflowError as e:
            print(L,j,'unresolved',e,flush=True)
            break
