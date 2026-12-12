"""Direct replay of the two sharp index cutoffs for OEIS A239963.

No imports beyond the Python standard library. In contrast with factoring
p-1 and checking selected powers, this computes the multiplicative order
directly by multiplication and records every new minimum-index record.
"""
from math import isqrt


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def period(g, p):
    x = g
    for d in range(1, p):
        if x == 1:
            return d
        x = x * g % p
    raise ValueError(f"No period for ({g}, {p})")


def least_index(p):
    for k in range(1, p):
        g = k * (k + 1) // 2
        if g >= p:
            break
        if period(g, p) == p - 1:
            return k
    raise ValueError(f"No triangular primitive root for {p}")


def main():
    records = []
    count = 0
    for p in range(5, 10392):
        if prime(p):
            k = least_index(p)
            count += 1
            if not records or records[-1][1] < k:
                records.append((p, k))
    print("Prime count from 5 through 10391 inclusive =", count)
    print("Record pairs (p, least index) =", records)
    assert records[-2:] == [(1151, 18), (10391, 19)]


if __name__ == '__main__':
    main()
