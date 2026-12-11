"""Finite exclusion for products of two infinite odd-exponent prime chains.
All tests use integers, Fermat failures prune composites only.
"""
from math import isqrt
from functools import lru_cache
from collections import Counter
import sys,time

@lru_cache(500000)
def possible(n):
    return n >= 7 and n%6==1 and all(b==n or pow(b,n-1,n)==1 for b in (2,3,5))
def primes(N):
    s=bytearray([1])*(N+1)
    for i in range(2,isqrt(N)+1):
        if s[i]:
            s[i*i::i]=bytes((N-i*i)//i+1)
    return [p for p in range(7,N+1,6) if s[p]]
def nodes(U,N):
    # All pairs 7<=p<q<=N, A=3^u, A(p-1)(q-1)<2^K<Apq
    from bisect import bisect_right
    P=primes(N)
    for u in range(1,U+1):
        A=3**u
        for i,p in enumerate(P):
            step=A*(p-1)
            b=1 << (step*(p-1)).bit_length()
            while b<A*p*N:
                lo=max(p,b//(A*p))
                hi=min(N,1+(b-1)//step)
                for j in range(bisect_right(P,lo,i+1),bisect_right(P,hi,i+1)):
                    yield p,P[j],A,b
                b*=2

def tree(p,q,A,b,depth=0,last=0):
    D=A*p*q
    E=D-b
    if E<=0 or A*(p-1)*(q-1)>=b:
        return depth-1
    if depth>=150:
        raise RuntimeError((p,q,A,b))
    assert p<q
    ans=depth
    for x,y in ((p,q),(q,p)):
        # globally least new prime z exceeds all earlier added primes.
        t=max(1, (D//(E*x)).bit_length())
        t+=1-t%2
        z=(x<<t)-1
        if z>last and z!=y and (z+1)*E<4*D and possible(z):
            ans=max(ans,tree(min(y,z),max(y,z),A,b<<t,depth+1,z))
    return ans

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use unoptimized Python')
    U,N=map(int,sys.argv[1:])
    stats=Counter()
    best=-1
    t=time.monotonic()
    for node in nodes(U,N):
        d=tree(*node)
        if d>best:
            print('record',d,node[:3],node[3].bit_length()-1,flush=True)
            best=d
        stats[d]+=1
    print(U,N,'nodes',sum(stats.values()),'depth',dict(sorted(stats.items())),time.monotonic()-t)
