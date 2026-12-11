"""Independent dyadic packet search using frontiers and a deficit upper bound.
False positives of Fermat tests only add branches. No non-integer pruning.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod

if not __debug__:
    raise RuntimeError('No optimized Python.')
S=1<<192
def ceil(a,b):
    return (a+b-1)//b

@lru_cache(maxsize=100000)
def possible(n):
    return n>=5 and n%2 and n%3 and all(n==b or pow(b,n-1,n)==1 for b in (2,3,5,7))

@lru_cache(maxsize=250000)
def control(z,s,x,horizon):
    # Candidate parents q satisfy q+1=z·2^k, q≥x, k≥1.
    j=max(1,(x//z).bit_length())
    u=z<<j
    while u<horizon:
        if possible(u-1):
            # Deficit from an unseen chain beginning q. Compare the first
            # three possible successive doublings. If the next 2q−1 is
            # composite, any parent is ≥4q−1, or ≥8q−1 if q ≡ 1 mod 3 and no 3 remains.
            q=u-1
            total=0
            for _ in range(3):
                total+=ceil(S,q+1)
                if not possible(2*q-1):
                    r=4 if s or q%3!=1 else 8
                    return total+ceil(2*S,r*q)
                q=2*q-1
            return total+ceil(2*S,q+1)
        u*=2
    return ceil(2*S,u)

def allowed(p):
    return p in (5,17,257,65537) or p%128==1


def run(C,lo,hi,cap=90,limit=75000,verbose=False,forbidden=(),even=False):
    # tuple of frontier primes, total cost spent, total binary weight
    states={((),0,0,1)}
    for m in range(3,cap+1):
        X=1<<m
        nxt=set()
        horizon=X<<11
        pw3=[3**j for j in range(C+2)]
        @lru_cache(maxsize=40000)
        def power(z,left):
            return max(control(z*pw3[t],left-t,X,horizon) for t in range(left+1))
        @lru_cache(None)
        def tips(left):
            u=2*X
            while u<horizon and not possible(u-1):
                u*=2
            mers=ceil(4*S,u)
            return mers+left*max((control(pw3[t],left-t,X,horizon) for t in range(1,left+1)),default=0)

        @lru_cache(maxsize=40000)
        def extra(f,L):
            # If even one child of the unseen designated charged root
            # is unseen, its successor is divisible by 6 times a prime >=X.
            # Otherwise enumerate the potentially larger contributions.
            best=6*X
            def choose(i,d):
                nonlocal best
                if d*6>=best:return
                u=6*d
                for j in range(L+1):
                    if u>=best:break
                    if u>X and (u-1) not in forbidden and allowed(u-1) and possible(u-1):
                        best=u;break
                    u*=3
                for t in range(i,len(f)):
                    if 6*d*f[t]>=best:break
                    choose(t+1,d*f[t])
            choose(0,1)
            return ceil(S,best)

        def test(f,c,k,r):
            P=prod(f)*r
            T=(pw3[c]<<k)*(1 if r==1 else 3)
            if T*hi.denominator>P*hi.numerator:
                return
            L=C-c
            # Required inverse-abundance deficit of the unprocessed part.
            D=S-((S*T*lo.denominator)//(P*lo.numerator))
            if D<=0:
                nxt.add((f,c,k,r));return
            D-=tips(L)
            if even and r==1 and D>0:
                D-=extra(f,L)
            if D<=0:
                nxt.add((f,c,k,r));return
            # Processed frontier vertices may each pay for at most one
            # minimal new chain. For a chain with j frontier children,
            # split a sufficient upper bound equally between these j.
            best={p:power(p,L) for p in f}
            if sum(best.values())>=D:
                nxt.add((f,c,k,r));return
            for j in range(2,len(f)+1):
                # No subset of size ≥j can contribute more per child.
                a=ceil(2*S,X*j)
                b=ceil(S,prod(f[:j])*j)
                m0=min(a,b)
                if all(v>=m0 for v in best.values()):break
                if sum(max(m0,v) for v in best.values())<D:return
                for part in combinations(f,j):
                    z=prod(part)
                    # product of children ≤(q+1)/2
                    if min(best[p] for p in part)>=ceil(S,z*j):continue
                    val=ceil(power(z,L),j)
                    for p in part:
                        if val>best[p]:best[p]=val
            if sum(best.values())>=D:
                nxt.add((f,c,k,r))

        for f,c,k,r0 in states:
            def step(index,remaining,new,c,k,r):
                if index==len(choices):
                    test(tuple(sorted(remaining))+tuple(sorted(new)),c,k,r)
                    return
                p,u,s,j=choices[index]
                if not u<=remaining:
                    step(index+1,remaining,new,c,k,r);return
                if c+s<=C:
                    step(index+1,remaining-u,new+(p,),c+s,k+j,r)
                if even and r==1 and s>=1 and allowed(p) and c+s<=C+1:
                    step(index+1,remaining-u,new,c+s-1,k+j,p)
                step(index+1,remaining,new,c,k,r)
            choices=[]
            def add(pos,d,used):
                if d>X//2:return
                for s in range(C-c+1+(even and r0==1)):
                    z=d*pw3[s]
                    if z>X//2:break
                    j=((X//2)//z).bit_length()
                    p=(z<<j)-1
                    if p not in forbidden and possible(p):
                        choices.append((p,frozenset(used),s,j))
                for i in range(pos,len(f)):
                    if f[i]*d>X//2:break
                    add(i+1,d*f[i],used+(f[i],))
            add(0,1,())
            step(0,frozenset(f),(),c,k,r0)
        if verbose:print(m,len(nxt),flush=True)
        if len(nxt)>limit:break
        if not nxt:return m
        states=nxt
    return None




if __name__=='__main__':
    for f in [(31,61),(23,137,547)]:
        print(f,flush=True)
        stop=run(4,Q(243,128)*(1-Q(1,1<<112)),Q(243,128),cap=115,limit=300000,verbose=True,forbidden=f,even=True)
        assert stop is not None
        print("empty at",stop,flush=True)
