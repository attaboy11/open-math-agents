"""Certify composite neighbors in the residual prime-tuple case of Erdős 891."""
import argparse
import hashlib
import json
from math import isqrt

def primes_below(bound):
    sieve = bytearray(b'\1') * bound
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(bound - 1) + 1):
        if sieve[p]:
            sieve[p*p:bound:p] = b'\0' * len(range(p*p, bound, p))
    return [p for p, prime in enumerate(sieve) if prime]

def scan(bound, max_trial):
    primes = primes_below(max_trial)
    tally = {'proper_divisor': 0, 'fermat_witness': 0}
    remaining = []
    digest = hashlib.sha256()
    count = 0
    for u in range(2, bound+1, 3):
        for v in range(4, bound+1, 6):
            s = 3 * (4**u) * (9**v)
            m = s*s
            values = (s-1,s+1,m//2-1,m//2+1,m//3-1)
            witness = next(((i,p) for p in primes for i,x in enumerate(values) if p<x and x%p==0),None)
            kind = 'proper_divisor'
            if witness is None:
                kind = 'fermat_witness'
                witness = next(((i,base) for base in (2,3,5,7,11,13) for i,x in enumerate(values)
                                if base < x and pow(base, x-1, x) != 1),None)
            count += 1
            if witness is None:
                remaining.append((u,v))
                continue
            i,w = witness
            tally[kind] += 1
            digest.update(f'{u},{v},{i},{kind},{w}\n'.encode())
    return dict(bound_inclusive=bound, trial_primes_below=max_trial,
                exponent_conditions='u = 2 mod 3 and v = 4 mod 6',
                pairs=count, witnesses=tally, uncertified=remaining, witness_sha256=digest.hexdigest())

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('bound',type=int)
    parser.add_argument('--trial',type=int,default=500)
    args=parser.parse_args()
    print(json.dumps(scan(args.bound,args.trial),indent=2))
