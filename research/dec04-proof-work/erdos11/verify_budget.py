"""Exact certificate for the bounded-prime contribution to Erdős #11's H1.

Run with Python 3. The default cutoff is 4^12. All inequalities use
integers. Memory use is linear in the prime cutoff and the small-L sweep.
"""
from array import array
from hashlib import sha256
from math import isqrt
import argparse
import json


def smallest_factors(limit):
    table = array("I", range(limit + 1))
    for i in range(2, isqrt(limit) + 1):
        if table[i] == i:
            for j in range(i * i, limit + 1, i):
                if table[j] == j:
                    table[j] = i
    return table


def unique_prime_factors(n, table):
    while n > 1:
        q = table[n]
        yield q
        while n % q == 0:
            n //= q


def verify(prime_limit):
    if not 1500 <= prime_limit <= 16_777_216:
        raise ValueError("Select a prime cutoff from 1500 to 16777216")
    factors = smallest_factors(prime_limit)
    denominator = 10**15
    threshold = 1500**2
    changes = array("i", [0]) * threshold
    count = weight = 0
    exceptions = []
    digest = sha256()
    for p in range(3, prime_limit + 1, 2):
        if factors[p] != p:
            continue
        count += 1
        # Fermat gives ord_p(2) | p-1. Divide out all redundant prime factors.
        primes = list(unique_prime_factors(p - 1, factors))
        d = p - 1
        for q in primes:
            while d % q == 0 and pow(2, d // q, p) == 1:
                d //= q
        square = p * p
        r = d if pow(2, d, square) == 1 else d * p
        # Independently verify the defining order identities modulo p².
        assert pow(2, r, square) == 1
        assert all(pow(2, r // q, square) != 1 for q in [p, *primes] if r % q == 0)
        if r == d:
            exceptions.append([p, r])
        digest.update(f"{p} {r}\n".encode("ascii"))
        weight += (denominator + r - 1) // r
        if square < threshold:
            changes[square] += (square + r - 1) // r
            # ceil(L/r) increases at L=br+1. Start strictly after p enters.
            for point in range(((square - 1) // r + 1) * r + 1, threshold, r):
                changes[point] += 1
    # For L>=1500², #odd primes <=sqrt(L)/2 <= L/3000.
    # Hence a sufficient bound is weight/denominator + 1/3000 <= 321/1000.
    assert 3000 * weight + denominator <= 963 * denominator
    running = best_numerator = best_at = 0
    for L in range(1, threshold):
        running += changes[L]
        if L >= 8:
            assert 1000 * running <= 321 * L
            if best_at == 0 or best_numerator * L < running * best_at:
                best_numerator, best_at = running, L
    return {
        "prime_cutoff": prime_limit,
        "odd_prime_count": count,
        "wieferich_primes_and_square_orders": exceptions,
        "order_table_sha256_ascii_decimal_p_space_r_lf": digest.hexdigest(),
        "reciprocal_sum_upper_numerator": weight,
        "reciprocal_sum_upper_denominator": denominator,
        "small_L_verified_inclusive": [8, threshold - 1],
        "small_L_maximizing_first_L": best_at,
        "small_L_maximum_numerator": best_numerator,
        "uniform_bound_numerator": 321,
        "uniform_bound_denominator": 1000,
        "untruncated_L_verified_inclusive": [8, (prime_limit + 1)**2 - 1],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime-limit", type=int, default=16_777_216)
    args = parser.parse_args()
    print(json.dumps(verify(args.prime_limit), indent=2))
