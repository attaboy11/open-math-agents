"""Check each path from a divisor of the binary seed to a forced square."""
import gzip,json
from pathlib import Path
from math import prod,gcd
from fractions import Fraction
if not __debug__: raise RuntimeError('Run without -O')
data=json.loads(gzip.decompress(Path(__file__).with_name('binary.json.gz').read_bytes()))
proved={2}
for m,(b,fs) in sorted((int(k),v) for k,v in data['lucas'].items()):
    assert m>2 and len({p for p,k in fs})==len(fs)
    assert all(p in proved and k>=1 for p,k in fs)
    assert prod(p**k for p,k in fs)==m-1
    assert pow(b,m-1,m)==1
    assert all(gcd(pow(b,(m-1)//p,m)-1,m)==1 for p,k in fs)
    proved.add(m)
assert not data['ecpp']
print(len(proved),'primes checked by Lucas including 2 as the base case')
bases=set()
for d,path,p,u,v in data['exclusions']:
    assert d>=25 and d%2==1 and d not in bases
    bases.add(d)
    src={0}
    def divides(a,t):
        assert a in src
        return pow(2,d,t)==t-1 if a==0 else (a+1)%t==0
    for a,q in path:
        assert q>3 and q in proved and divides(a,q)
        src.add(q)
    assert p>3 and p in proved and divides(u,p) and divides(v,p)
    if u==v: assert divides(u,p*p)
def covered(a):
    return any(d<=a and a%d==0 for d in bases)
print(len(bases),'excluded bases with every odd multiple')
assert all(covered(a) for a in range(25,1433,2)) and not covered(1433)
print('All odd a = 25..1431 excluded by the core. First gap at 1433.')
small=(3,5,7,11,13,17,19,23)
primes={p for p in bases if p in proved}
def smooth(a):
    for p in small:
        while a%p==0:a//=p
    return a==1
assert all(p in proved for p in small)
assert all(smooth(a) or any(a%p==0 for p in primes) for a in bases)
assert covered(27) and all(covered(p*p) for p in small[1:])
possible={1,3,9}
for p in small[1:]:
    possible|={x*p for x in possible}
survive={x for x in possible if not covered(x)}
print('Possible small parts',sorted(survive))
assert survive==set(range(1,24,2))
f=prod(p-1 for p in small)/Fraction(prod(small))
g=prod(p-1 for p in primes)/Fraction(prod(primes))
density=1-f*g*sum(Fraction(1,t) for t in survive)
print(len(primes),'prime bases, largest',max(primes))
print('Certified relative density among odd exponents',round(float(100*density),10),'percent')
from wider import check_wide
lo,hi=check_wide(f*g,primes)
assert lo>Fraction(757283503875,10**12) and hi<Fraction(757283503876,10**12)
