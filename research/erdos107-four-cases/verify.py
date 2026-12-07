"""Replay one of four geometric subcases directly from its Lean file (Python 3.9+)."""
import argparse
from collections import Counter
import hashlib
from itertools import combinations, product
import json
from pathlib import Path

from unpack import unpack

PARENT_BLOB = 'a6890b804d5ef8a946de184e865a55187843e88d'


def verify_target(number, parent, candidate):
    data = parent.read_bytes()
    prefix = ('blob ' + str(len(data))).encode() + b'\0'
    assert hashlib.sha1(prefix + data).hexdigest() == PARENT_BLOB
    step = parent.read_text().split(f'def H{number} : Prop :=', 1)[1].split('/-- Part', 1)[0]
    name = 'R_' + parent.stem.replace('.', '_')
    assert f'theorem OMA.solution : OMA.{name}.H{number} := by' in candidate
    common = [
        '∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true',
        '¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false)',
        '¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false)',
        '¬ (h 4 5 6 = false ∧ h 9 10 11 = false)',
        'h 4 5 6 = false',
    ]
    both = 'h 1 2 3 = true ∧ h 11 12 13 = true'
    front = 'h 1 2 3 = true'
    last = 'h 4 7 8 = true'
    endings = {
        1: [both],
        2: [f'¬ ({both})', front],
        3: [f'¬ ({both})', f'¬ ({front})', last],
        4: [f'¬ ({both})', f'¬ ({front})', f'¬ ({last})'],
    }
    assert ' →\n  '.join(common + endings[number] + ['cupCap6 h']) in step


def anchor_models(number):
    def run(i):
        return (i, i + 1, i + 2)

    keys = [run(i) for i in (0, 1, 2, 4, 6, 7, 9, 11, 12, 13)] + [(4, 7, 8)]
    models = []
    for signs in product((False, True), repeat=len(keys)):
        value = dict(zip(keys, signs))
        if not (value[run(6)] and value[run(7)]):
            continue
        if not all(any(value[run(i)] for i in group) for group in [(0, 1, 2), (11, 12, 13)]):
            continue
        if value[run(4)] or not (value[run(4)] or value[run(9)]):
            continue
        # The parent applies this ordered list of three decisions to the remaining colorings.
        if value[run(1)] and value[run(11)]:
            selected = 1
        elif value[run(1)]:
            selected = 2
        elif value[4, 7, 8]:
            selected = 3
        else:
            selected = 4
        if selected == number:
            models.append(value)
    assert models
    return len(keys), models


def verify_premises(data, models):
    triples = data['variables']
    assert len(triples) == 560 and set(triples) == set(combinations(range(16), 3))
    index = {t: k + 1 for k, t in enumerate(triples)}
    counts = Counter()
    database = []

    def clause(negative, positive):
        return frozenset([-index[t] for t in negative] + [index[t] for t in positive])

    for item in data['premises']:
        literals = frozenset(item['lits'])
        assert all(0 < abs(literal) <= 560 for literal in literals)
        kind, points, *_ = item['origin']
        points = tuple(points)
        counts[kind] += 1

        def satisfied(assignment):
            return any(assignment[triples[abs(literal) - 1]] == (literal > 0) for literal in literals)

        if kind in ('unit', 'assumption'):
            assert all(satisfied(model) for model in models)
        elif kind == 'packet':
            assert len(points) == 4 and tuple(sorted(set(points))) == points
            variables = list(combinations(points, 3))
            for signs in product((False, True), repeat=4):
                a, b, c, d = signs
                if a == b == c or (a == b and c == d) or b == c == d:
                    assert satisfied(dict(zip(variables, signs)))
        elif kind in ('cup5', 'cap6'):
            assert len(points) == (5 if kind == 'cup5' else 6)
            assert tuple(sorted(set(points))) == points
            triples_in_chain = [points[k:k+3] for k in range(len(points) - 2)]
            expected = clause(triples_in_chain, []) if kind == 'cup5' else clause([], triples_in_chain)
            assert literals == expected
        elif kind == 'mixed44':
            a, b, x, y, u, v = points
            assert a < x < y < b and a < u < v < b
            assert literals == clause([(a, x, y), (x, y, b)], [(a, u, v), (u, v, b)])
        elif kind == 'mixed35':
            a, b, x, u, v, w = points
            assert a < x < b and a < u < v < w < b
            assert literals == clause([(a, x, b)], [(a, u, v), (u, v, w), (v, w, b)])
        else:
            raise ValueError(f'Unexpected premise {kind}')
        database.append(literals)
    return database, counts


def resolve(database, rows):
    steps = 0
    for chain in rows:
        assert chain and all(1 <= k <= len(database) for k in chain)
        current = database[chain[0] - 1]
        for k in chain[1:]:
            other = database[k - 1]
            pivots = {literal for literal in current if -literal in other}
            assert len(pivots) == 1
            pivot = pivots.pop()
            current = current.difference((pivot,)) | other.difference((-pivot,))
            steps += 1
        database.append(current)
    assert database[-1] == frozenset()
    return steps


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('number', type=int, choices=(1, 2, 3, 4))
    parser.add_argument('parent', type=Path)
    parser.add_argument('candidate', type=Path)
    args = parser.parse_args()
    raw = args.candidate.read_bytes()
    code = raw.decode('utf-8')
    verify_target(args.number, args.parent, code)
    key_count, models = anchor_models(args.number)
    data = unpack(code)
    database, counts = verify_premises(data, models)
    resolutions = resolve(database, data['rows'])
    result = dict(
        step=f'H{args.number}', source_sha256=hashlib.sha256(raw).hexdigest(),
        parent_blob=PARENT_BLOB, original_anchors_truth_assignments=2**key_count,
        matching_anchor_models=len(models), clauses_verified_semantically=counts,
        retained_premises=sum(counts.values()), retained_learned_rows=len(data['rows']),
        single_pivot_resolutions=resolutions, final_clause=[],
    )
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
