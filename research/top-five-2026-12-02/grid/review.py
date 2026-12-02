"""Independent integer checks for grid minimality and the six-point obstruction."""
from itertools import combinations, product


def area_row(x, triple):
    i, j, k = triple
    row = [0] * len(x)
    row[i], row[j], row[k] = x[k] - x[j], x[i] - x[k], x[j] - x[i]
    return tuple(row)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def sign(a):
    return (a > 0) - (a < 0)


def five_patterns(x):
    triples = list(combinations(range(5), 3))
    rows = [area_row(x, t)[1:4] for t in triples]
    minors = {abc: det(*(rows[i] for i in abc))
              for abc in combinations(range(10), 3)}
    for abc, value in minors.items():
        labels = {v for i in abc for v in triples[i]}
        assert bool(value) == (len(labels) == 5)

    # All four-row cofactor relations, including three-row relations obtained
    # by padding a dependent triple with a row outside its plane.
    supports = set()
    for group in combinations(range(10), 4):
        coefficients = [(-1)**j * minors[group[:j] + group[j+1:]] for j in range(4)]
        assert all(sum(c * rows[i][j] for c, i in zip(coefficients, group)) == 0
                   for j in range(3))
        if any(coefficients):
            first = sign(next(c for c in coefficients if c))
            supports.add(tuple((i, first * sign(c)) for i, c in zip(group, coefficients) if c))

    def feasible(s):
        for support in supports:
            signs = {s[i] * coefficient for i, coefficient in support}
            if len(signs) == 1:
                return False
        return True

    patterns = {s for s in product((-1, 1), repeat=10) if feasible(s)}
    return [sign(v) for v in minors.values()], patterns


def six_obstruction():
    x, y = (0, 1, 5, 6, 7, 8), (0, 1, 2, -1, -1, -2)
    all_areas = {t: dot(area_row(x, t), y) for t in combinations(range(6), 3)}
    assert len(all_areas) == 20 and all(all_areas.values())
    selected = [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]
    actual = [all_areas[t] for t in selected]
    assert actual == [-3, 1, -1, 1]
    certificate = [sign(v) for v in actual]
    uniform_rows = [area_row(range(6), t) for t in selected]
    raw = [sum(c * row[i] for c, row in zip(certificate, uniform_rows)) for i in range(6)]
    assert raw == [0] * 6
    print('Six-point witness, 20 nonzero areas; selected:', actual, '; uniform row sum:', raw)


if __name__ == '__main__':
    base, patterns = five_patterns((0, 1, 2, 3, 4))
    assert len(patterns) == 62 and base.count(0) == 20
    for grid in [(0, 2, 3, 8, 10), (-103, -3, 4, 9, 10), (0, 1, 1000, 1001, 9000)]:
        assert five_patterns(grid) == (base, patterns)
    print('Five-point grid: 62 of 1024 strict signs feasible; 20 of 120 three-row minors vanish.')
    six_obstruction()
