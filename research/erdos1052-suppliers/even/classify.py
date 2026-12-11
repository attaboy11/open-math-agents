"""Arithmetic portion of the even-exponent classification.
Run from a writable directory. No optimizations (-O), no third-party packages.
"""
import json, sys
from math import gcd, prod
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
import io

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'supply'))
import suppliers as search
data=json.loads((here/'powers.json').read_text())
proved={2}
for p,(b,f) in sorted((int(m),record) for m,record in data['lucas'].items()):
    assert p>2 and all(t in proved and k>=1 for t,k in f)
    assert len(set(t for t,_ in f))==len(f)
    assert prod(t**k for t,k in f)==p-1
    assert pow(b,p-1,p)==1
    assert all(gcd(pow(b,(p-1)//t,p)-1,p)==1 for t,_ in f)
    proved.add(p)

assert [r[0] for r in data['rows']]==list(range(24,111))
for a,edges,q,u,v in data['rows']:
    have={0}
    def check(i,p):
        assert i in have
        return (1+(i or 2**a))%p==0
    for i,p in edges:
        assert p>3 and p in proved and check(i,p)
        have.add(p)
    assert q>3 and q in proved and check(u,q) and check(v,q)
    if u==v: assert check(u,q*q)
print(len(proved)-1, 'Lucas proofs, 87 collisions for a from 24 through 110')

def factor(n):
    out=[]
    p=2
    while p*p<=n:
        while n%p==0:
            out.append(p)
            n//=p
        p+=1
    if n>1: out.append(n)
    return out

# A duplicate above three certifies impossibility.
def expand(sources):
    stack=list(sources)
    seen=set()
    while stack:
        for p in factor(stack.pop()):
            if p<=3: continue
            if p in seen: return None
            seen.add(p)
            stack.append(1+p)
    return seen

def g(p):return Q(p+1,p)
def v2(p):return (p&-p).bit_length()-1
def weight(S):return prod(g(p) for p in S)
def small(a):
    forced=expand([2**a+1])
    if forced is None: return 0
    special={7,23}-forced
    best=0
    for pick in [set(),{7},{23},{7,23}]:
        if not pick<=special:continue
        selected=forced|pick
        slots=a-sum(v2(p+1) for p in selected)
        if slots<0:continue
        chosen=[]
        p=5
        while len(chosen)<slots:
            if (p not in special|forced and factor(p)==[p] and
                all((1+p)%t for t in forced)):
                chosen.append(p)
            p+=2
        best=max(best,g(2**a)*g(3**8)*weight(selected)*weight(chosen))
    return best

upper=max(small(a) for a in range(1,24))
assert upper<2
print('a from 1 through 23 and even e >= 8, upper bound',upper)
wins=[]
for e in [2,4,6]:
    for a in range(1,24):
        S=expand([2**a+1,3**e+1])
        if S is None:continue
        if g(2**a)*g(3**e)*weight(S)==2:
            wins.append((a,e,tuple(sorted(S)),2**a*3**e*prod(S)))
assert wins==[(1,2,(5,),90)]
print('small exact solutions (a,e,S,n)',wins)

# The weaker target must reproduce the exact three inputs to tail.cpp.
known=['4d04f00fb8b8e3a7937ee973300d25e329be9ba24bb6889b54fe38a5d056b039',
       '9209fe1d105cccc6c6907b86b603467b0a99b9748e472fc0e02009eb2696c61f',
       'fc8bc472fb819766dc1a978bf12183bf1dfeb04816803f8a61058fade3a93bac']
search.TARGET=2/(g(2**111)*g(3**764))
assert Q(1,2**111)+Q(1,3**764)<Q(1,2**110)
for mode,digest in enumerate(known,1):
    reserve=([8192] if mode==3 else [])+[search.LARGE]
    with redirect_stdout(io.StringIO()):
        rows=search.enumerate_prefixes(mode,1000,reserve)[2]
    actual=sha256(''.join(' '.join(map(str,r))+'\n' for r in rows).encode()).hexdigest()
    assert actual==digest
    print('mode',mode,'weaker target identical seeds',len(rows),actual)
