"""Match both label orders and both global orientation signs in a 32-point archive."""
import argparse
import hashlib
import json
from itertools import combinations
from math import comb
from pathlib import Path

CORE_DELETION = (0, 15, 31)
CORE_SHA = '475a7ea037a7b22a132f5b7ec1639940c8f9bec2eb79c5fefc9ec5f99517504e'
EXPECTED_NAMES = {f'{family}-{i}' for family in ('tree', 'walk') for i in range(1, 9)}

def orientation(a, b, c):
    determinant = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    if not determinant:
        raise ValueError(f'collinear triple {a}, {b}, {c}')
    return 1 if determinant > 0 else -1

def points(path):
    p = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    if len(p) != 32 or any(len(row) != 2 for row in p):
        raise ValueError(f'{path} does not contain 32 points')
    return p

def signed_table(p):
    table = {}
    for a,b,c in combinations(range(len(p)), 3):
        s = orientation(p[a],p[b],p[c])
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            table[i,j,k] = s
            table[k,j,i] = -s
    return table

def compare(p, tests):
    signs = signed_table(p)
    hits = []
    n = len(p)
    for dropped in combinations(range(n), 3):
        subset = [x for x in range(n) if x not in dropped]
        for label_order, q in [('increasing',subset),('decreasing',subset[::-1])]:
            # The first triple fixes the only possible global sign.
            flip = signs[q[0],q[1],q[2]] * tests[0][3]
            for i,j,k,expected in tests:
                if signs[q[i],q[j],q[k]] != flip * expected:
                    break
            else:
                hits.append({'deleted':dropped,'label_order':label_order,'global_sign':flip})
    return hits

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('point_directory',type=Path)
    parser.add_argument('receipt',type=Path)
    args = parser.parse_args()
    files = sorted(args.point_directory.glob('*.points'))
    if {p.stem for p in files} != EXPECTED_NAMES:
        raise ValueError('expected exactly the sixteen named archived files')
    source = args.point_directory/'walk-1.points'
    core = [a for i,a in enumerate(points(source)) if i not in CORE_DELETION]
    core_bytes = ''.join(f'{x} {y}\n' for x,y in core).encode()
    if hashlib.sha256(core_bytes).hexdigest() != CORE_SHA:
        raise ValueError('input does not match certified 29-point core')
    tests = [(i,j,k,orientation(core[i],core[j],core[k])) for i,j,k in combinations(range(29),3)]
    assert len(tests) == comb(29,3) and tests[0][:3] == (0,1,2)
    reports = []
    for path in files:
        hits = compare(points(path),tests)
        reports.append({'background':path.stem,'sha256_points':hashlib.sha256(path.read_bytes()).hexdigest(),
                        'subsets_examined':comb(32,3),'hits':hits,
                        'distinct_matching_deletions':len({m['deleted'] for m in hits})})
        print(path.stem,reports[-1]['distinct_matching_deletions'],len(hits),flush=True)
    distinct=sum(x['distinct_matching_deletions'] for x in reports)
    backgrounds=[x['background'] for x in reports if x['hits']]
    receipt={'reference':'walk-1.points','reference_deletion':CORE_DELETION,'reference_core_sha256':CORE_SHA,
             'proof_cnf_sha256':'35925aa9294b9d4e0e72889376331a52e5bd316c810bbf9812116ff1f23c4757',
             'proof_lrat_sha256':'9234ca80e7cca85952598377bf16a20bc32967871988e40f29da878e50f192ba',
             'triples_per_match':len(tests),'subsets_examined':sum(x['subsets_examined'] for x in reports),
             'label_orders_per_subset':2,'global_signs_allowed':[1,-1],
             'distinct_matching_subsets':distinct,'matching_maps_with_sign':sum(len(x['hits']) for x in reports),
             'additional_deletion_subcases':distinct-1,'additional_backgrounds':sorted(set(backgrounds)-{'walk-1'}),
             'cases':reports}
    args.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print('covered',distinct,'additional backgrounds',receipt['additional_backgrounds'])

if __name__=='__main__':
    main()
