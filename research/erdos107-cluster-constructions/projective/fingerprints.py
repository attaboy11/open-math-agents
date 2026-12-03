"""Distinguish projective order types by invariants across their clean affine charts."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent

def max_incident_eight_edges(source):
    ps = [tuple(map(Fraction, line.split())) for line in source.read_text().splitlines()]
    at = Counter()
    for i,j in combinations(range(len(ps)),2):
        a,b = ps[i],ps[j]
        left = 0
        for k,c in enumerate(ps):
            if k in (i,j):
                continue
            d=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
            if not d:
                raise ValueError('collinear triple')
            left += d>0
        if min(left,len(ps)-2-left)==8:
            at[i]+=1
            at[j]+=1
    return max(at.values(),default=0)

def main():
    extras = {row['name']:row['convex_hexagons'] for row in json.loads((here/'extra/receipt.json').read_text())}
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'encode'
        subprocess.run(['c++','-O3','-std=c++17',here/'extra/encode.cpp','-lgmpxx','-lgmp','-o',exe],check=True)
        for source in sorted((here/'points').glob('*.points')):
            msg = subprocess.run([exe,source,os.devnull],check=True,capture_output=True,text=True).stderr
            baseline = int(re.search(r'hexagons=(\d+)',msg).group(1))
            other = extras.get(source.stem)
            hexagons = [baseline] if other is None else sorted((baseline,other))
            rows.append({'name':source.stem,'convex_hexagons_by_clean_chart':hexagons})
    groups={}
    for row in rows:
        groups.setdefault(tuple(row['convex_hexagons_by_clean_chart']),[]).append(row['name'])
    collisions=[names for names in groups.values() if len(names)>1]
    if collisions!=[['six','weighted']]:
        raise ValueError(collisions)
    candidates={}
    for name in collisions[0]:
        candidates[name]={}
        for label,folder in [('baseline','points'),('other','extra/points')]:
            candidates[name][label]=max_incident_eight_edges(here/folder/(name+'.points'))
    if max(candidates['six'].values())==max(candidates['weighted'].values()):
        raise ValueError('colliding second invariant')
    output={'distinct_projective_order_types':len(groups)+1,'hexagon_signatures':rows,
            'unique_hexagon_signatures':len(groups),'collision':collisions[0],
            'largest_number_of_incident_eight_edges_by_clean_chart':candidates}
    (here/'fingerprints.json').write_text(json.dumps(output,indent=2)+'\n')
    print(output['distinct_projective_order_types'],candidates)

if __name__=='__main__':main()
