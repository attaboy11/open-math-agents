"""Independently verify the earliest modular rejection for every oriented prime-base triple."""
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import gcd,lcm,prod
from pathlib import Path
import json
import hashlib

from check import order,sieve


def auxiliary(period):
    """Highest qualifying power through r³ for each prime r, via the Carmichael exponent."""
    moduli=[]
    for r in sieve(period+1):
        accepted=[]
        for a in (1,2,3):
            exponent=1 if r==2 and a==1 else 2 if r==2 and a in (2,3) else (r-1)*r**(a-1)
            if period%exponent==0:
                accepted.append(r**a)
        if accepted:
            moduli.append(max(accepted))
    return moduli


@cache
def projection(p,other,L):
    """Modulo p, quotient out the unused exponent increments of the other odd power."""
    h=order(pow(other,L,p),p)
    b=pow(2,L*h,p)
    logs={}
    cur=1
    while cur not in logs:
        logs[cur]=len(logs)
        cur=cur*b%p
    assert cur==1
    # Indexed by exponents 3..L+2. Multiplying a target by the sign is done after projection.
    even_inv=[pow(2,-e*h,p) for e in range(3,L+3)]
    other_powers=[pow(other,t*h,p) for t in range(3,L+3)]
    return logs, even_inv, other_powers, h


@cache
def auxiliary_rows(a,L,M):
    return tuple(pow(a,k,M) for k in range(3,L+3))


@cache
def even_lookup(L,M):
    lookup=defaultdict(list)
    for i,v in enumerate(auxiliary_rows(2,L,M)):lookup[v].append(i)
    return lookup


def candidate(p,q,out,L,M):
    # These exponent-one identities have explicit lifts. Check those integer lifts
    # directly, including each prime and every auxiliary factor simultaneously.
    gap=q-p
    if out==q and gap>=8 and gap.bit_count()==1:
        k=gap.bit_length()-1
        Y=1+lcm(L,p-1,q-1)
        combined=M*p*q
        assert (pow(2,k,combined)+pow(p,Y,combined)-pow(q,Y,combined))%combined==0
        return True
    s2,sp,sq=[-1 if v==out else 1 for v in (2,p,q)]
    ep, evenp,qp,hp = projection(p,q,L)
    eq, evenq,pq,hq = projection(q,p,L)
    sigp=pow(-s2*sq,hp,p)
    sigq=pow(-s2*sp,hq,q)
    common=gcd(len(ep),len(eq))
    es=even_lookup(L,M)
    for f,v in enumerate(auxiliary_rows(p,L,M)):
        rhsq=sigq*pq[f] % q
        for h,w in enumerate(auxiliary_rows(q,L,M)):
            rhsp=sigp*qp[h] % p
            for e in es.get((-s2*(sp*v+sq*w))%M, ()):
                rp=ep.get(rhsp*evenp[e]%p)
                rq=eq.get(rhsq*evenq[e]%q)
                if rp is not None and rq is not None and rp%common==rq%common:
                    return True
    return False


def run(path):
    spec=json.loads(path.read_text())
    primes=[p for p in sieve(spec['high']) if p>2 and p>=spec['low']]
    active={(p,q,out) for p,q in combinations(primes,2) for out in (2,p,q)}
    stages=[]
    for stage in spec['stages']:
        L=stage['period']
        factors=auxiliary(L)
        assert sorted(factors)==sorted(stage['factors'])
        M=prod(factors)
        eliminated={row for row in active if not candidate(*row,L,M)}
        wanted={tuple(row) for row in stage['excluded']}
        assert eliminated==wanted,(L,sorted(eliminated^wanted)[:3])
        active-=eliminated
        stages.append({'period':L,'excluded':len(eliminated),'remaining':len(active)})
    survivors={tuple(row) for row in spec['unresolved']}
    gaps={(p,q,q) for p,q in combinations(primes,2) if q-p>=8 and (q-p).bit_count()==1}
    assert survivors==active==gaps
    return {'checked_classes':3*len(primes)*(len(primes)-1)//2,
            'input_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'stages':stages,'surviving_power_of_two_gaps':len(gaps),
            'exact_modular_witness_exponents':'x=log2(q-p), y=z=1+lcm(L,p-1,q-1)',
            'all_earliest_rejection_sets_match':True}

if __name__=='__main__':
    d=Path(__file__).resolve().parent
    print(json.dumps(run(d.parent/'large-support/joined-certificates.json'),indent=2))
