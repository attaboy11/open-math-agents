"""Verify the compact fixed-prime-base Beal census certificate using only Python's standard library."""
import hashlib
import json
import math
import sys
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def reject(reason):
    raise ValueError(reason)


def load(path):
    return json.loads(path.read_bytes())


@lru_cache(maxsize=None)
def orbit(base, modulus):
    x = pow(base, 3, modulus)
    residues = set()
    while x not in residues:
        residues.add(x)
        x = x * base % modulus
    return residues


def no_sum(a, b, c, modulus):
    left = [orbit(base, modulus) for base in (a, b, c)]
    # Reexpress the congruence modulo m as a three-term zero-sum. Test the
    # Cartesian product of the two smallest sets regardless of their role.
    left[2] = {(-v) % modulus for v in left[2]}
    left.sort(key=len)
    target = {(-v) % modulus for v in left[2]}
    return all((x+y) % modulus not in target for x in left[0] for y in left[1])


def verify_lifts(triple, periods, factors):
    if not periods or not factors or any(type(q) is not int or q < 2 for q in factors):
        reject('missing period chain or invalid modulus')
    # Retain every available divisor, even when its supplied multiple does
    # not yet have the required period.  All supplied factors are small.
    divisors = set()
    for q in factors:
        for d in range(1,math.isqrt(q)+1):
            if q % d == 0:
                divisors.update((d,q//d))
    previous = 1
    # These are the offsets of x,y,z from 3, reduced modulo the old period.
    surviving = {(0, 0, 0)}
    sizes = []
    for period in periods:
        if type(period) is not int or period <= previous or period % previous:
            reject('invalid period refinement')
        # A direct power check proves periodicity from exponent 3 without a
        # totient, primality, coprimality, or multiplicative-order assumption.
        active = [q for q in divisors if all(pow(b, 3+period, q) == pow(b, 3, q) for b in triple)]
        modulus = math.lcm(*active)
        if not all(pow(b,3+period,modulus) == pow(b,3,modulus) for b in triple):
            reject('modulus did not pass the independent periodicity test')
        ratio = period // previous
        step = {b: pow(b, previous, modulus) for b in triple}
        @lru_cache(maxsize=None)
        def lifts(base, prior_index):
            power = pow(base, 3+prior_index, modulus)
            values = []
            for digit in range(ratio):
                values.append((prior_index+digit*previous,power))
                power = power * step[base] % modulus
            return values
        @lru_cache(maxsize=None)
        def targets(index):
            values = {}
            for exponent, val in lifts(triple[2],index):
                values.setdefault(val,[]).append(exponent)
            return values
        nxt = set()
        for i, j, k in surviving:
            lookup = targets(k)
            for u, x in lifts(triple[0],i):
                for v, y in lifts(triple[1],j):
                    # Multiple exponent classes can map to the same RHS value.
                    for w in lookup.get((x+y) % modulus, ()):
                        nxt.add((u,v,w))
        surviving = nxt
        sizes.append(len(nxt))
        previous = period
        lifts.cache_clear()
        targets.cache_clear()
        if not surviving:
            break
    if surviving:
        reject(f'{triple} has {len(surviving)} residual classes with this certificate')
    return sizes


def main():
    if len(sys.argv) not in (2,3):
        raise SystemExit('usage: compact_independent.py certificates.json [receipt.json]')
    path = Path(sys.argv[1])
    data = load(path)
    if data['prime_bound'] != 97:
        reject('unexpected prime bound')
    primes = [n for n in range(2,98) if all(n%d for d in range(2,math.isqrt(n)+1))]
    expected = {(a,b,c) for a,b in combinations(primes,2) for c in primes if c not in (a,b)}
    if len(primes) != 25 or len(expected) != 6900:
        reject('equation inventory incorrect')
    left = expected.copy()
    orbit_counts = []
    for modulus in data['orbit_moduli']:
        if type(modulus) is not int or modulus < 2:
            reject('invalid orbit modulus')
        excluded = {t for t in left if no_sum(*t, modulus)}
        left -= excluded
        orbit_counts.append([modulus,len(excluded)])
    orbit_total = len(expected)-len(left)
    details=[]
    for group in data['lift_certificates']:
        triple = tuple(group['triple'])
        if triple not in left:
            reject(f'unexpected, duplicate or unnecessary lift certificate {triple}')
        counts = verify_lifts(triple,group['period_chain'],group['moduli'])
        details.append({'triple':triple,'survivor_counts':counts})
        left.remove(triple)
    if left:
        reject(f'missing exclusions for {len(left)} triples including {min(left)}')
    report = {'certificate_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
              'prime_count':len(primes),'distinct_equations':len(expected),
              'orbit_exclusions':orbit_total, 'lift_exclusions':len(details),
              'orbit_counts':orbit_counts, 'lifts':details, 'all_verified':True}
    if len(sys.argv)==3:
        Path(sys.argv[2]).write_text(json.dumps(report,indent=2)+'\n')
    print(f'{orbit_total} orbit exclusions plus {len(details)} lifted exclusions cover {len(expected)} distinct triples.')
if __name__=='__main__':
    main()
