"""Validate membership, file integrity and coverage of the verified direct pair certificates."""
from hashlib import sha256
from pathlib import Path
import json,zipfile
base=Path(__file__).resolve().parent
hept={10,11,12,13,14,15,32}
todo={tuple(sorted([h,j])) for h in hept for j in range(33) if j not in hept}
expected=todo-{(13,20)}
rows=[]
for file in sorted((base/'certs').glob('*.zip')):
    with zipfile.ZipFile(file) as z:
        assert z.testzip() is None and set(z.namelist())=={'result.json','origin.jsonl','trim.cnf','trim.lrat'}
        record=json.loads(z.read('result.json'));a,b=record['deleted']
        assert (a,b) in expected and file.name==f'{a:02}-{b:02}.zip'
        assert record['solver']=='UNSAT' and record['added_points']==2 and record['old_points']==31
        assert record['points_sha256']=='97bd48fd4bf84e38ce1e5273d08ccd8560276e64fcc17b72840c9bac8b72ffc2'
        assert len(z.read('origin.jsonl').splitlines())==record['lazy_clauses']
        rows.append(dict(deleted=[a,b],file='certs/'+file.name,bytes=file.stat().st_size,
                         sha256=sha256(file.read_bytes()).hexdigest(),retained_geometric_cuts=record['lazy_clauses']))
got={tuple(row['deleted']) for row in rows}
assert got==expected and len(rows)==181
print(json.dumps(dict(model='All realizations of each prescribed 31-point order type with two arbitrary additional points in general position.',
  verified_cases=len(rows),related_pair_directly_checked_in_companion=[13,20],bytes=sum(r['bytes'] for r in rows),
  receipts=rows),indent=2))
