"""Reproduce the finite part of the factorial-input classification for A358074."""
from bisect import bisect_right
from math import factorial, isqrt, prod


def primes_below(limit):
    prime = bytearray([1]) * limit
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit - 1) + 1):
        if prime[p]:
            start = p * p
            prime[start::p] = bytes(1 + (limit - 1 - start) // p)
    return [p for p in range(2, limit) if prime[p]]


def main():
    limit = 6550
    primes = primes_below(limit)
    inspected = 0
    survivors = []
    for i in range(2, limit):
        lo = bisect_right(primes, i // 2)
        hi = bisect_right(primes, i)
        interval_primes = primes[lo:hi]
        assert interval_primes
        q = interval_primes[0]
        modulus = prod(interval_primes)
        quotient_mod = 1
        for m in range(i + 1, 2 * q):
            inspected += 1
            quotient_mod = quotient_mod * m % modulus
            if quotient_mod == 1:
                difference = factorial(m) - factorial(i)
                root = isqrt(difference)
                survivors.append((i, m, difference, root))
    assert inspected == 65722
    assert [(i, m) for i, m, _, _ in survivors] == [(2, 3), (6, 8), (10, 13)]
    assert [(i, m, r) for i, m, d, r in survivors if r * r == d] == [(2, 3, 2)]
    print(f"Examined {inspected:,} candidate pairs with 2 <= i < {limit}.")
    for i, m, d, r in survivors:
        print(f"i={i}, m={m}, difference={d}, floor_sqrt={r}, square={r*r == d}")


if __name__ == "__main__":
    main()
