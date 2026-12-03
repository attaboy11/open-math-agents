"""Extract old comparison values from the cited archived fingerprints."""
from pathlib import Path
import hashlib,json,sys
previous=Path(sys.argv[1])
charts_file=previous/'review/all-charts.json';old=json.loads(charts_file.read_text())
other_file=previous/'review/mutated-all-charts.json';walk=json.loads(other_file.read_text())
refs=dict(input_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [charts_file,other_file]},
          earlier_32_backgrounds={r['name']:r['convex_counts_4_to_7'][:3] for book in [old,walk] for r in book['seeds']},
          previous_42=[[row[0],row[1],row[2],*row[3:6]] for row in old['old_clean_charts']])
assert len(refs['earlier_32_backgrounds'])==16 and len(refs['previous_42'])==42
print(json.dumps(refs,indent=2))
