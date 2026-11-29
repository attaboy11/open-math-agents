"""Compare direct integer-line incidences with the positive factor-pair count."""

from collections import Counter
from itertools import combinations
from math import gcd, isqrt


def direct(lower, upper, gap):
    points = [(x, x * x) for x in lower] + [(x, x * x + gap) for x in upper]
    pairs_per_line = Counter()
    for (x, y), (s, t) in combinations(points, 2):
        a, b = t - y, x - s
        c = -a * x - b * y
        scale = gcd(a, b)
        if a < 0 or (a == 0 and b < 0):
            scale = -scale
        pairs_per_line[a // scale, b // scale, c // scale] += 1
    assert all(count <= 6 for count in pairs_per_line.values())
    return sum(count == 6 for count in pairs_per_line.values())


def factor_pairs(gap):
    return [(u, gap // u) for u in range(1, isqrt(gap) + 1)
            if gap % u == 0 and u < gap // u]


def interval_count(bound, gap):
    return sum(max(0, bound + 1 - u - v) for u, v in factor_pairs(gap))


def subset_count(lower, upper, gap):
    return sum(x + u + v in lower and x + u in upper and x + v in upper
               for u, v in factor_pairs(gap) for x in lower)


if __name__ == '__main__':
    interval_cases = 0
    for bound in range(21):
        xs = range(bound + 1)
        for gap in range(1, 65):
            assert direct(xs, xs, gap) == interval_count(bound, gap), (bound, gap)
            interval_cases += 1
    subset_cases = 0
    subsets = [{i for i in range(5) if mask >> i & 1} for mask in range(32)]
    for lower in subsets:
        for upper in subsets:
            for gap in (1, 2, 3, 4, 6, 9):
                assert direct(lower, upper, gap) == subset_count(lower, upper, gap)
                subset_cases += 1
    print(f'{interval_cases} interval and {subset_cases} subset cases passed.')
