"""Verify cross-checks and totals against the coordinate and certificate receipts."""
import json
from math import comb
from pathlib import Path
here=Path(__file__).resolve().parent
def read(f):return json.loads((here/f).read_text())
r=read('results.json');d=read('disjoint.json');cells=read('cell-check.json');rot=read('rotation.json')
o=read('old-fingerprints.json');proof=read('type-certificates.json');w=read('walk.json')
assert w['raw']==w['collinear']+w['duplicate_patterns']+w['no_event_or_x_order']+w['new_scored_patterns']
assert w['new_scored_patterns']==w['heptagon_free']+w['with_heptagon']
assert len(r)==len(cells)==len(rot)==len(proof)==len(d['backgrounds'])==24
sets=[set(a['name'] for a in cases) for cases in (r,cells,rot,proof,d['backgrounds'])]
assert all(s==sets[0] for s in sets)
H={x['hexagons'] for x in r}
assert len(H)==24 and not H&{v[2] for v in o['earlier_32_backgrounds'].values()} and not H&{v[5] for v in o['previous_42']}
assert all(x['minimum']==x['direct_audit']['counts'][7]==1 and x['direct_audit']['largest_convex_size']==7 for x in r)
assert all(x['minimum']==1 and x['minimizing_cells']>0 for x in cells)
assert all(x['matching_reference_subset_pairs']==0 for x in d['backgrounds'])
assert d['reference_30_subsets']==comb(33,30) and all(s['compared_30_subsets']==comb(32,30) for s in d['backgrounds'])
assert all(x['status']=='independently audited geometry and verified UNSAT' for x in proof)
print(json.dumps(dict(background_search=w,retained_and_certified_order_types=len(r),
    distinct_affine_insertion_cells=sum(x['distinct_affine_cells'] for x in r),
    repeated_edge_side_visits=sum(x['edge_side_visits'] for x in r),
    cells_attaining_exact_minimum=sum(x['minimizing_cells'] for x in cells),
    minima=sorted(set(x['minimum'] for x in r)),checked_30_subset_fingerprint_pairs=len(r)*comb(32,30)*comb(33,30),
    unlabeled_equal_fingerprint_pairs=0,
    no_deep_below_split_in_any_generic_projection=[z['name'] for z in rot if z['not_strongly_connected']==0]),indent=2))
