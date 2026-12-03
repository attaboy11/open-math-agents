"""Verify that each compact CNF clause follows from the stated partial order type."""
import argparse
from itertools import combinations
import json
from pathlib import Path


def verify(prefix, points_file):
    certificate = json.loads(prefix.with_suffix('.json').read_text())
    points = [tuple(map(int, line.split())) for line in points_file.read_text().splitlines()]
    n = certificate['old_point_count']
    assert n == len(points) and n >= 6
    signs = {}
    for i, j, k, sign in certificate['required_triples']:
        assert 0 <= i < j < k < n and sign in (-1, 1) and (i, j, k) not in signs
        a, b, c = (points[t] for t in (i, j, k))
        det = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        assert sign * det > 0
        signs[i, j, k] = sign

    def turn(i, j, k):
        q = i, j, k
        return (-1)**sum(a > b for a, b in combinations(q, 2)) * signs[tuple(sorted(q))]

    pairs = {q: i for i, q in enumerate(combinations(range(n), 2), 1)}

    def side(i, j):
        return pairs[i, j] if i < j else -pairs[j, i]

    def geometric_clause(record):
        kind, *data = record
        if kind == 'triangle':
            a, b, c = data
            s = turn(a, b, c)
            return (s*side(a, b), s*side(b, c), s*side(c, a))
        if kind == 'pivot':
            p, anchor, a, b, branch = data
            assert anchor == (1 if p == 0 else 0) and branch in (0, 1)
            sa = 1 if a == anchor else turn(p, anchor, a)
            sb = 1 if b == anchor else turn(p, anchor, b)
            assert sa*sb*turn(p, a, b) == 1
            d, v, w = len(pairs)+p+1, sa*side(p, a), sb*side(p, b)
            return (-d, -v, w) if branch == 0 else (d, v, -w)
        assert kind == 'hex'
        *cycle, outside = data
        assert len(cycle) == len(set(cycle)) == 6 and 0 <= outside < 6
        edges = list(zip(cycle, cycle[1:] + cycle[:1]))
        for a, b in edges:
            assert all(turn(a, b, c) == 1 for c in cycle if c not in (a, b))
        return tuple(side(a, b) * (1 if i == outside else -1) for i, (a, b) in enumerate(edges))

    rows = prefix.with_suffix('.cnf').read_text().splitlines()
    expected = [geometric_clause(record) for record in certificate['premise_origins']]
    assert rows[0].split() == ['p', 'cnf', str(len(pairs)+n), str(len(expected))]
    assert [tuple(map(int, row.split())) for row in rows[1:]] == [(*row, 0) for row in expected]
    return {'name': prefix.name, 'old_triples_prescribed': len(signs), 'clauses_verified': len(expected)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('points', type=Path)
    args = parser.parse_args()
    print(json.dumps([verify(p.with_suffix(''), args.points/(p.stem+'.points'))
                      for p in sorted(args.directory.glob('*.cnf'))], indent=2))
