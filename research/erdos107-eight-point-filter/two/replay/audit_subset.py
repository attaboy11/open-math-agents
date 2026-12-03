"""Check the geometric provenance of each distinct retained input clause."""
import hashlib
import itertools
import json
import math
import subprocess
from collections import Counter
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def parse_dimacs(data):
    header = None
    rows = []
    for line in data.splitlines():
        fields = line.split()
        if not fields or fields[0] == b'c':
            continue
        if fields[0] == b'p':
            require(header is None and not rows and len(fields) == 4 and fields[1] == b'cnf', 'bad DIMACS header')
            header = tuple(map(int, fields[2:]))
            continue
        require(header is not None, 'missing DIMACS header')
        row = tuple(map(int, fields))
        require(row and row[-1] == 0 and all(0 < abs(t) <= header[0] for t in row[:-1]), 'bad literal')
        rows.append(tuple(sorted(row[:-1])))
    require(header is not None and header[1] == len(rows), 'DIMACS count mismatch')
    return header[0], rows


def orientation(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


class Geometry:
    def __init__(self, points, fresh):
        n = len(points)
        self.n, self.fresh = n, fresh
        pairs = {q: i for i, q in enumerate(itertools.combinations(range(n), 2), 1)}
        self.block = len(pairs) + n
        last = fresh * self.block
        self.variables = {}
        for q in itertools.combinations(range(n + fresh), 3):
            a, b, c = q
            if c < n:
                z = orientation(points[a], points[b], points[c])
                require(z != 0, 'collinear core triple')
                self.variables[q] = z > 0
            elif b < n:
                self.variables[q] = (c - n) * self.block + pairs[a, b]
            else:
                last += 1
                self.variables[q] = last
        # Old-only triples are constants. ID last+1 is a reserved sentinel, never a geometric sign.
        gate = last + 1
        self.lex = set()
        for k in range(fresh - 1):
            guard = ()
            for j in range(1, 21):
                a, b = k * self.block + j, (k + 1) * self.block + j
                self.lex.add(tuple(sorted(guard + (-a, b))))
                gate += 1
                self.lex.add(tuple(sorted(guard + (a, b, gate))))
                self.lex.add(tuple(sorted(guard + (-a, -b, gate))))
                guard = (-gate,)
        self.last = gate

    def origin(self, row, reason):
        require(len(row) == len({abs(t) for t in row}), 'repeated variable in geometric clause')
        # Evaluate the literals under the (partial) assignment falsifying this disjunction.
        false_values = {abs(t): -1 if t > 0 else 1 for t in row}
        def sign(a, b, c):
            q = (a, b, c)
            value = self.variables[tuple(sorted(q))]
            s = (1 if value else -1) if type(value) is bool else false_values.get(value, 0)
            return (-1 if (int(a>b) + int(a>c) + int(b>c)) % 2 else 1) * s
        kind, *labels = reason
        require(all(type(i) is int and 0 <= i < self.n+self.fresh for i in labels)
                and len(labels) == len(set(labels)), 'invalid certificate labels')
        if kind == 'gp':
            p, a, b, c, d = labels
            values = (sign(p,a,b)*sign(p,c,d), -sign(p,a,c)*sign(p,b,d), sign(p,a,d)*sign(p,b,c))
            require(values[0] != 0 and len(set(values)) == 1, 'invalid three-term determinant witness')
        elif kind == 'area':
            a, b, c, d = labels
            values = (-sign(a,b,c), sign(a,b,d), sign(b,c,d), sign(c,a,d))
            require(values[0] != 0 and len(set(values)) == 1, 'invalid affine-area witness')
        elif kind == 'hull':
            require(len(labels) == 7, 'wrong cycle length')
            old = [a for a in labels if a < self.n]
            new = [a for a in labels if a >= self.n]
            require(len(old) >= 3 and all(sign(*q) == 1 for q in itertools.combinations(old, 3)), 'old cycle is not CCW convex')
            def inserts(order):
                cycle = old.copy()
                for point in order:
                    sides = [sign(u,v,point) for u,v in zip(cycle,cycle[1:]+cycle[:1])]
                    if 0 in sides or sides.count(-1) != 1:
                        return False
                    cycle.insert(1+sides.index(-1),point)
                return any(cycle == labels[k:]+labels[:k] for k in range(7))
            require(any(inserts(p) for p in itertools.permutations(new)), 'no supported convex insertion order')
        else:
            raise ValueError('unknown geometric reason')
        return kind


def audit(points_file, metadata, cnf, reasons, work, encoder, foundation):
    source = points_file.read_bytes()
    require(sha(source) == metadata['points_sha256'], 'source points hash mismatch')
    points = [tuple(map(int,l.split())) for l in source.splitlines()]
    require(len(points) == 33 and all(len(p)==2 and max(map(abs,p)) <= 100000000 for p in points), 'invalid source points')
    deleted = metadata['deleted']
    require(deleted == sorted(set(deleted)) and all(type(i) is int and 0<=i<33 for i in deleted), 'invalid deleted labels')
    fresh = len(deleted)
    require(1 <= fresh <= 5, 'unsupported number of free labels')
    core = [pt for i,pt in enumerate(points) if i not in deleted]
    core_path, base_path = work/'core.points', work/'one.cnf'
    core_path.write_text(''.join(f'{x} {y}\n' for x,y in core))
    subprocess.run([encoder, core_path, base_path], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    subprocess.run([foundation, core_path, base_path], check=True, stdout=subprocess.DEVNULL)
    geom = Geometry(core, fresh)
    block, base_rows = parse_dimacs(base_path.read_bytes())
    require(block == geom.block, 'wrong one-point variable count')
    base = set(base_rows)
    max_var, rows = parse_dimacs(cnf)
    require(max_var == geom.last, 'wrong combined variable count')
    indexed = {}
    for index,reason in reasons:
        require(type(index) is int and 0<=index<len(rows) and rows[index] not in indexed, 'invalid or duplicate reason index')
        indexed[rows[index]] = reason
    counts = Counter()
    for row in set(rows):
        require(row, 'unexpected empty input clause')
        blocks = {(abs(t)-1)//block for t in row}
        if len(blocks) == 1:
            k = next(iter(blocks))
            if k < fresh:
                relative = tuple(sorted(t - (k*block if t>0 else -k*block) for t in row))
                if relative in base:
                    counts['foundation'] += 1
                    indexed.pop(row,None)
                    continue
        if row in geom.lex:
            counts['symmetry'] += 1
            indexed.pop(row,None)
            continue
        require(row in indexed, f'no geometric reason for {row}')
        counts[geom.origin(row,indexed.pop(row))] += 1
    require(not indexed, 'unconsumed origin rows')
    return {'clauses':len(rows),'distinct':len(set(rows)),'distinct_by_origin':dict(sorted(counts.items()))}
