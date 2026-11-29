"""Rediscover modular obstructions by growing the exponent periods.

Run from any directory. Prints counts and the period chain found for every hard
case. The included verifier checks the smaller certificates shipped alongside.
"""

from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod

from verify import orbit_excludes, lift_excludes


@cache
def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factors(n):
    """Prime factors as (prime, multiplicity) pairs."""
    out = []
    p = 2
    while p * p <= n:
        count = 0
        while n % p == 0:
            n //= p
            count += 1
        if count:
            out.append((p, count))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


@cache
def primary(period):
    """Prime powers q dividing the search modulus for a given exponent period."""
    divisors = [1]
    for p, exponent in factors(period):
        divisors = [d * p**j for d in divisors for j in range(exponent + 1)]
    result = []
    for d in sorted(divisors):
        p = d + 1
        if p > 2_000_000 or not is_prime(p):
            continue
        q = p
        for e in (2, 3):
            unit_period = p**(e - 1) * (p - 1)
            if p == 2 and e == 3:
                unit_period //= 2
            if period % unit_period == 0:
                q = p**e
        result.append(q)
    return result


def main():
    primes = [n for n in range(2, 98) if is_prime(n)]
    unresolved = [tuple(p for p in triple if p != c) + (c,)
                  for triple in combinations(primes, 3) for c in triple]
    warmups = [2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 32, 49, 64]
    small_periods = [2, 3, 4, 6, 8, 10, 12, 18, 20, 24, 28, 30, 36, 40,
                     42, 48, 60, 72, 84, 90, 96, 120, 144, 168, 180, 210]
    menu = warmups + [prod(primary(d)) for d in small_periods]
    for modulus in menu:
        unresolved = [t for t in unresolved if not orbit_excludes(t, modulus)]
    print(f'{6900-len(unresolved)} direct orbit exclusions')
    for bases in unresolved:
        chain = [2, 6, 12, 60, 420, 840, 2520]
        # To detect imitation by powers below 3, allow q^3 for each base
        # prime q. First align the q-1 unit orders, then add q and q^2.
        targets = {(q - 1) * q**e for q in bases for e in (0, 1, 2)}
        required = [(p,k) for n in targets for p,k in factors(n)]
        factors_needed = {p: max(k for q,k in required if q == p)
                          for p,_ in required}
        for p, exponent in sorted(factors_needed.items()):
            while chain[-1] % p**exponent:
                chain.append(chain[-1] * p)
        for j in range(7, len(chain) + 1):
            period = chain[j - 1]
            if lift_excludes(bases, chain[:j], primary(period)):
                print(bases, chain[:j])
                break
        else:
            raise ValueError(f'unresolved: {bases}')
    print('All 6900 fixed-base equations excluded.')


if __name__ == '__main__':
    main()
