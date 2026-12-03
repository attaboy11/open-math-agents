"""Independent exact rechart atlas, supporting-edge witness check, and polygon DP."""
from fractions import Fraction
from functools import cmp_to_key
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def atlas(points):
    # With unit y coefficient a separating line has value t*x+y+c.
    # Every open sign cell is realized this way, up to global sign:
    # perturb zero y coefficient within the cell and normalize.
    events = set()
    for (x, y), (u, v) in combinations(points, 2):
        if x != u:
            events.add(Fraction(y-v, u-x))
    events = sorted(events)
    slopes = [events[0]-1, events[-1]+1]
    for lo, hi in zip(events, events[1:]):
        slopes.append(Fraction(lo.numerator+hi.numerator, lo.denominator+hi.denominator))
    n = len(points)
    full = (1 << n) - 1
    chart = {0: (0, 0, 1)}
    for slope in slopes:
        a, b = slope.numerator, slope.denominator
        projected = sorted((a*x + b*y, i) for i, (x, y) in enumerate(points))
        prefix = 0
        for (v, i), (w, _) in zip(projected, projected[1:]):
            require(v < w, 'non-generic slope')
            prefix |= 1 << i
            canon = min(prefix, full ^ prefix)
            chart.setdefault(canon, (2*a, 2*b, -v-w))
    require(len(chart) == n*(n-1)//2 + 1, 'wrong number of topes')
    return chart


def oriented_edges(points):
    n = len(points)
    rows = [[0] * n for _ in points]
    for i, (x, y) in enumerate(points):
        for j, (u, v) in enumerate(points):
            if i == j:
                continue
            for k, (a, b) in enumerate(points):
                if k == i or k == j:
                    continue
                cross = (u-x)*(b-y) - (v-y)*(a-x)
                require(cross != 0, 'three collinear input points')
                if cross > 0:
                    rows[i][j] |= 1 << k
    return rows


def verify_heptagon(witness, old_rows, chart, n):
    # A pair is an undirected supporting hull edge exactly when all other
    # selected points lie strictly on a common side. Flipping either of
    # the pair's signs affects every other point uniformly and cancels.
    indices = [i for i in range(n) if witness >> i & 1]
    require(witness >> n == 0 and len(indices) == 7, 'invalid witness size')
    count = 0
    for i, j in combinations(indices, 2):
        others = witness ^ (1 << i) ^ (1 << j)
        left = (old_rows[i][j] ^ chart) & others
        if left == 0 or left == others:
            count += 1
    require(count == 7, 'witness has a non-extreme vertex')


def longest_polygon(points, representative, old_rows):
    # At the leftmost vertex, sort all possible later vertices by angle.
    # Strictly left-turning subsequences in this order close convexly.
    n = len(points)
    a, b, c = representative
    div = [a*x+b*y+c for x, y in points]
    require(all(div), 'invalid chart representative')
    t = 0
    while True:
        x_pos = [Fraction(x+t*y+t*t, d) for (x,y), d in zip(points, div)]
        if len(set(x_pos)) == n:
            break
        t += 1
    ordered = sorted(range(n), key=x_pos.__getitem__)
    sign = [d < 0 for d in div]

    def left(i, j, k):
        return bool(old_rows[i][j] >> k & 1) ^ sign[i] ^ sign[j] ^ sign[k]

    best = 2
    for idx, pivot in enumerate(ordered[:-2]):
        def angle(i, j):
            if i == j:
                return 0
            return -1 if left(pivot, i, j) else 1
        rays = sorted(ordered[idx+1:], key=cmp_to_key(angle))
        length = [[0]*len(rays) for _ in rays]
        for j, middle in enumerate(rays):
            for k in range(j+1, len(rays)):
                end = rays[k]
                score = 3
                for i in range(j):
                    if left(rays[i], middle, end):
                        score = max(score, length[i][j]+1)
                length[j][k] = score
                best = max(best, score)
    return best


def verify(points_path, records_path):
    points = [tuple(map(int, row.split())) for row in points_path.read_text().splitlines()]
    n = len(points)
    require(n == 32 and all(len(p) == 2 for p in points), 'expected 32 planar points')
    charts = atlas(points)
    seen = set()
    old_rows = oriented_edges(points)
    survivors = {}
    for row in records_path.read_text().splitlines():
        s, witness = map(int, row.split())
        require(s in charts and s not in seen, 'unexpected or repeated chart')
        seen.add(s)
        if witness:
            verify_heptagon(witness, old_rows, s, n)
        else:
            length = longest_polygon(points, charts[s], old_rows)
            require(length < 7, 'missed a convex heptagon')
            survivors[s] = length
    require(seen == set(charts), 'missing chart data')
    return dict(name=points_path.stem, points_sha256=sha256(points_path.read_bytes()).hexdigest(),
                records_sha256=sha256(records_path.read_bytes()).hexdigest(), charts=len(charts),
                checked_heptagons=len(charts)-len(survivors), clean_chart_maxima=survivors)


def main():
    here = Path(__file__).resolve().parent
    base = here.parent
    files = sorted((base/'points').glob('*.points'))
    require(len(files) == 26, 'expected all 26 inputs')
    results = [verify(path, base/'records'/(path.stem+'.txt')) for path in files]
    output = dict(inputs=len(results), checked_charts=sum(r['charts'] for r in results),
                  checked_heptagon_witnesses=sum(r['checked_heptagons'] for r in results), cases=results)
    (here/'receipt.json').write_text(json.dumps(output, indent=2)+'\n')
    print({k:v for k,v in output.items() if k != 'cases'})
    print('Surviving chart maxima', [(r['name'],r['clean_chart_maxima']) for r in results])


if __name__ == '__main__':
    main()
