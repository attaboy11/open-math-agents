"""Rebuild the endpoint sigma data from scratch and check the four-neighbor comparisons."""
from math import isqrt
import json


def verify():
    start = 29_885_909
    size = 256
    # Directly sum all divisors in complementary pairs.
    sigma = []
    for n in range(start, start + size):
        value = 0
        for d in range(1, isqrt(n) + 1):
            if n % d == 0:
                q = n // d
                value += d
                if q != d:
                    value += q
        sigma.append(value)
    antisigma = [n * (n + 1) // 2 - s for n, s in enumerate(sigma, start)]
    pairs = []
    for i in range(size):
        for j in range(i + 1, min(size, i + 5)):
            if antisigma[i] == antisigma[j]:
                pairs.append([start + i, start + j])
    assert pairs == [[29_886_159, 29_886_160]]
    return dict(positive_indices=[start, start + size - 1], num_values=len(sigma), pairs=pairs)


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
