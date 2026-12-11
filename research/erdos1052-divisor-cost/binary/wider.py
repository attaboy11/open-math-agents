"""Verify the wide scan without trusting the search or its primality tests."""
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
import gzip

def check_wide(base_survival,core_primes):
    # Deterministic trial division for integers through 2^32.
    sieve=bytearray([1])*(65536+1)
    for p in range(2,257):
        if sieve[p]:
            for n in range(p*p,65537,p): sieve[n]=0
    primes=[p for p in range(2,65537) if sieve[p]]
    @lru_cache(100000)
    def factors(n):
        assert 1<=n<=2**32
        fs=[]
        for p in primes:
            if p*p>n: break
            while n%p==0:
                fs.append(p)
                n//=p
        if n>1:fs.append(n)
        return tuple(fs)

    from small import check_small
    check_small(factors)

    # Closure through the successor factors above 3. The empty return
    # signals a forced square, including two incoming edges to one prime.
    @lru_cache(100000)
    def descend(q):
        result={q}
        for r in factors(q+1):
            if r<=3: continue
            branch=descend(r)
            if not branch or branch & result:return frozenset()
            result.update(branch)
        return frozenset(result)
    def collision(roots):
        seen=set()
        for q in roots:
            branch=descend(q)
            if not branch or branch & seen:return True
            seen.update(branch)
        return False

    # Conditional on the part t supported on primes <=23, test each
    # distinct prime p only once. Any detected collision for h*p also
    # excludes t*p when h|t. The weights remain independent by CRT.
    parts=range(1,24,2)
    smallroots={t:{p for p in factors(2**t+1) if p>3} for t in parts}
    scale=10**18
    low={t:scale for t in parts}
    high=low.copy()
    seen=set()
    counts={t:0 for t in parts}
    bases=0
    with gzip.open(Path(__file__).with_name('wider.txt.gz'),'rt') as f:
        for line in f:
            p,*pairs=map(int,line.split())
            assert 1433<=p<=999983 and p not in core_primes and p not in seen and factors(p)==(p,)
            assert pairs and len(pairs)%2==0
            seen.add(p)
            lifted=[]
            for h,k in zip(pairs[::2],pairs[1::2]):
                assert h in parts and k>0
                q=1+2*h*k*p
                assert factors(q)==(q,) and pow(2,h*p,q)==q-1
                lifted.append((h,q))
            excluded=[]
            for t in parts:
                if not any(t%h==0 for h in excluded):
                    roots=smallroots[t] | {q for h,q in lifted if t%h==0}
                    if not collision(roots):continue
                    excluded.append(t)
                    bases+=1
                low[t]=low[t]*(p-1)//p
                high[t]=(high[t]*(p-1)+p-1)//p
                counts[t]+=1
            assert excluded
            if p==1433:assert 1 not in excluded
    lower=1-base_survival*sum(Fraction(high[t],scale*t) for t in parts)
    upper=1-base_survival*sum(Fraction(low[t],scale*t) for t in parts)
    print(len(seen),'additional primes through',max(seen),'generating',bases,'further bases')
    print('Additional primes excluded by part t',counts)
    def percent(n):
        return f'{n//10**10}.{n%10**10:010d}%'
    print('Relative density among odd exponents between',
          percent(10**12*lower//1),'and',percent(-(-10**12*upper//1)))
    return lower,upper
