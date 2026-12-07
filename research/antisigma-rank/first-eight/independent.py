"""Sum complementary divisors and classify all positive starts in the finite prefix."""
from math import isqrt
import json

limit = 16120
anti = []
for n in range(1, limit + 5):
    sigma = 0
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            q = n // d
            sigma += d + (q if q != d else 0)
    anti.append(n * (n + 1) // 2 - sigma)
pairs = [[n, n + d] for n in range(1, limit + 1) for d in range(1, 5)
         if anti[n - 1] == anti[n + d - 1]]
members = sorted({v for pair in pairs for v in pair if v <= limit})
assert members == [1, 2, 5, 6, 8585, 8586, 16119, 16120]
print(json.dumps(dict(pairs=pairs, first_eight=members), indent=2))
