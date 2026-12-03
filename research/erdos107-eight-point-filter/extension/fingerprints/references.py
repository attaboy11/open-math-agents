"""Extract the previously checked affine charts and 32-point seed count vectors."""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('review', type=Path)
parser.add_argument('out', type=Path)
args = parser.parse_args()
names = ('all-charts.json', 'mutated-all-charts.json')
files = [args.review / f for f in names]
records = [json.loads(f.read_bytes()) for f in files]
assert records[0]['old_clean_charts'] == records[1]['old_clean_charts']
refs=[{'name':f'{source} deletion {drop}, chart {mask}', 'counts':cs}
      for source,drop,mask,*cs in records[0]['old_clean_charts']]
for batch in records:
    refs.extend({'name':s['name'], 'counts':s['convex_counts_4_to_7']} for s in batch['seeds'])
assert len(refs)==58 and len({r['name'] for r in refs})==58
output={'source_sha256':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files},
        'entries':refs}
args.out.write_text(json.dumps(output,indent=2)+'\n')
