"""Primitive Beal configurations with bases 2,p,q for a specified prime interval."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def primitive_root(p):
    factors = [d for d in range(2, isqrt(p - 1) + 1) if (p - 1) % d == 0]
    divisors = {d for f in factors for d in (f, (p - 1) // f) if is_prime(d)}
    if is_prime(p - 1):
        divisors.add(p - 1)
    return next(g for g in range(2, p)
                if all(pow(g, (p - 1) // d, p) != 1 for d in divisors))


def required_logs(p, bases):
    needed = {b % p for b in bases if b % p}
    result = {}
    g = primitive_root(p)
    value = 1
    for n in range(p - 1):
        if value in needed:
            result[value] = n
            if len(result) == len(needed):
                break
        value = value * g % p
    assert result.keys() == needed
    return result


def linear_residue(a, rhs, m):
    """Solve a*x=rhs (mod m), returning one residue and its period."""
    d = gcd(a, m)
    if rhs % d:
        return None
    period = m // d
    return 0 if period == 1 else (rhs // d) * pow(a // d, -1, period) % period, period


def survives(p, q, output, logs):
    # Signs refer to the three powers in the zero-sum, in order 2,p,q.
    s2, sp, sq = (1 if base != output else -1 for base in (2, p, q))
    for f, h in product(range(2), repeat=2):
        # U=2^e vanishes mod 8 when e>=3. All odd squares are 1 mod 8.
        if (sp * pow(p, f, 8) + sq * pow(q, h, 8)) % 8:
            continue
        # Mod p, solve for e after eliminating the free part of h+2t.
        lp = logs[p]
        bp = lp[q % p]
        cp = (p - 1) // 2 if s2 == sq else 0
        left = linear_residue(lp[2], cp + bp * h, gcd(2 * bp, p - 1))
        # Mod q, eliminate the free part of f+2t in the same way.
        lq = logs[q]
        bq = lq[p % q]
        cq = (q - 1) // 2 if s2 == sp else 0
        right = linear_residue(lq[2], cq + bq * f, gcd(2 * bq, q - 1))
        if left and right and (left[0] - right[0]) % gcd(left[1], right[1]) == 0:
            return True
    return False


def finite_search(primes, bits, bucket_bits):
    """List all exact primitive solutions with all power terms below 2**bits."""
    powers = []
    by_value = {}
    for p in primes:
        y = 3
        v = p**y
        while v.bit_length() <= bits:
            powers.append((p, y, v))
            by_value[v] = (p, y)
            y += 1
            v *= p
    solutions = set()
    def record(u, v, two_exp, operation):
        if u[0] != v[0] and 3 <= two_exp < bits:
            solutions.add((operation, u[0], u[1], v[0], v[1], two_exp))

    # Small powers of two on either side. Store the lesser odd power first.
    for p, y, v in powers:
        for e in range(3, min(bucket_bits, bits)):
            w = 1 << e
            if v + w in by_value:
                record((p, y), by_value[v + w], e, 'difference')
            if w - v > v and w - v in by_value:
                record((p, y), by_value[w - v], e, 'sum')

    # For large powers of two, v ± v' vanishes modulo 2**bucket_bits.
    mask = (1 << bucket_bits) - 1
    buckets = defaultdict(list)
    checked = 0
    for p, y, v in powers:
        r = v & mask
        for key, operation in [(r, 'difference'), (-r & mask, 'sum')]:
            for q, z, w in buckets.get(key, ()):
                if p == q:
                    continue
                checked += 1
                n = abs(w - v) if operation == 'difference' else w + v
                if n & (n - 1) == 0:
                    if w < v:
                        record((q,z), (p,y), n.bit_length()-1, operation)
                    else:
                        record((p,y), (q,z), n.bit_length()-1, operation)
        buckets[r].append((p, y, v))
    return {'height_bits':bits, 'bucket_bits':bucket_bits,'odd_prime_powers':len(powers),
            'unequal_base_pairs_requiring_exact_large_power_test':checked,
            'solutions':sorted(solutions)}


def run(start, end, bits, bucket_bits):
    primes = [p for p in range(start, end + 1) if p > 2 and is_prime(p)]
    assert len(primes) >= 2
    logs = {p:required_logs(p, [2] + primes) for p in primes}
    counts = Counter()
    certificates = hashlib.sha256()
    for p, q in combinations(primes, 2):
        for kind, output in [('even output',2),('smaller odd output',p),('larger odd output',q)]:
            ok = survives(p, q, output, logs)
            counts[kind + (' unresolved' if ok else ' excluded')] += 1
            certificates.update(f'{p},{q},{output},{int(ok)}\n'.encode())
    return {'prime_range':[start,end], 'primes':primes, 'least_radical':2*primes[0]*primes[1],
            'oriented_base_choices':3*len(primes)*(len(primes)-1)//2,
            'modulus_8pq_counts':dict(counts),'classification_sha256':certificates.hexdigest(),
            'bounded_search':finite_search(primes,bits,bucket_bits)}


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--low',type=int,default=100000)
    a.add_argument('--high',type=int,default=101000)
    a.add_argument('--bits',type=int,default=16384)
    a.add_argument('--bucket-bits',type=int,default=40)
    opts=a.parse_args()
    print(json.dumps(run(opts.low,opts.high,opts.bits,opts.bucket_bits),indent=2))
