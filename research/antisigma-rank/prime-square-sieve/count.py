"""Count possible comparison pairs after the formal support and parity theorems."""
from math import isqrt
import json

N = 29_886_160
shapes = {factor * t * t for factor in (1, 2)
          for t in range(1, isqrt((N + 4) // factor) + 1)}
def possible_starts_with_shape(d):
    return {n for a in shapes for n in (a, a - d) if 1 <= n <= N}
counts = [
    (N + 1) // 2 + sum((n + 1) % 2 == 1 for n in possible_starts_with_shape(1)),
    sum((n + 2) % 2 == 0 for n in possible_starts_with_shape(2)),
    sum((n + 3) % 6 == 0 for n in possible_starts_with_shape(3)),
    (N + 4) // 30,
]
raw = 4 * N
print(json.dumps(dict(N=N, comparisons_unfiltered=raw, comparisons_by_gap=counts,
                      comparisons_retained=sum(counts), eliminated=raw-sum(counts),
                      removed_percent=round(100*(raw-sum(counts))/raw, 6)), indent=2))
