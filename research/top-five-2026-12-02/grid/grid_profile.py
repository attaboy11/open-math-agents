"""Evaluate the two grid identities on all six-point subsets of archived point files."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json

def scan(path):
    vertices = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    n = len(vertices)
    assert all(vertices[i][0] < vertices[i+1][0] for i in range(n-1))
    positive = {}
    for a, b, c in combinations(range(n), 3):
        p, q, r = (vertices[j] for j in (a,b,c))
        det = (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
        assert det != 0
        positive[a,b,c] = det > 0
    all_sets = bad = progressions = first = second = both = 0
    example = None
    for a,b,c,d,e,f in combinations(range(n), 6):
        all_sets += 1
        z = positive[a,b,c]
        cut_1 = (positive[a,d,e] != z and positive[b,d,f] == z and positive[c,e,f] != z)
        z = positive[a,b,d]
        cut_2 = (positive[a,c,e] != z and positive[b,c,f] == z and positive[d,e,f] != z)
        if cut_1 or cut_2:
            bad += 1
            first += cut_1
            second += cut_2
            both += cut_1 and cut_2
            if example is None:
                example = [a,b,c,d,e,f]
        xs = [vertices[j][0] for j in (a,b,c,d,e,f)]
        if all(xs[j+1] - xs[j] == xs[1] - xs[0] for j in range(1,5)):
            progressions += 1
            assert not cut_1 and not cut_2
    return {'background':path.stem, 'examined':all_sets, 'excluded_after_regridding':bad,
            'first':first, 'second':second, 'both':both, 'equally_spaced':progressions,
            'first_excluded_labels':example}

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('points_directory',type=Path)
    parser.add_argument('--only', help='scan files matching a named pattern',default='*.points')
    parser.add_argument('--out',type=Path)
    args = parser.parse_args()
    result = [scan(p) for p in sorted(args.points_directory.glob(args.only))]
    assert result
    payload = {'cases':result,'total_subsets':sum(x['examined'] for x in result),
               'excluded_after_regridding':sum(x['excluded_after_regridding'] for x in result),
               'actual_horizontal_progressions':sum(x['equally_spaced'] for x in result)}
    s=json.dumps(payload,indent=2)+'\n'
    if args.out:args.out.write_text(s)
    print(s)
