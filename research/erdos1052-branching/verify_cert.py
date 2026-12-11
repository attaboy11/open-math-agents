"""Check the exclusions by elementary integer arithmetic. No third-party libraries.

Each prime p has a full factorization of p-1. For each prime power r^k
in p-1 the supplied witness has order divisible by r^k modulo every
prime divisor t of p, so r^k divides t-1. Thus p-1 divides t-1 and t=p.

Node zero denotes 1+2^a. Every other node is a forced prime q whose
source value is 1+q. For any odd multiple of a, the original binary
seed divides the new seed. Induction along the edges forces each q into
S, since q>3 must divide the right side of the product equation.
Two distinct source values divisible by p, or one divisible by p^2,
are impossible for p>3 since S is a set of primes.
"""
from pathlib import Path
from math import gcd, prod
import json
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
data=json.loads(Path(__file__).with_name('certificates.json').read_text())
proved={2}
for p,rows in sorted((int(k),v) for k,v in data['primes'].items()):
    assert 2<p and len({r for r,k,b in rows})==len(rows)
    assert all(r in proved and k>=1 for r,k,b in rows)
    assert prod(r**k for r,k,b in rows)==p-1
    for r,k,b in rows:
        assert pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//r,p)-1,p)==1
    proved.add(p)
tests=data['exclusions']
assert [row[0] for row in tests]==list(range(25,150,2))
for a,path,p,u,v in tests:
    sources={0:2**a+1}
    for t,q in path:
        assert q>3 and q in proved and sources[t]%q==0
        sources[q]=q+1
    assert p>3 and p in proved and sources[u]%p==sources[v]%p==0
    if u==v:assert sources[u]%(p*p)==0
print('Checked',len(proved),'primes and',len(tests),'binary exclusions, covering every odd exponent from 25 through 149.')
