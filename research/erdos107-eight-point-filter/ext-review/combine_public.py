"""Recheck the complete two-point coverage from the two sets of published proof receipts."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
other=HERE.parent/'two/replay'
def digest(path):return sha256(path.read_bytes()).hexdigest()
pts=(HERE/'compact.points').read_bytes()
assert pts==(other/'compact.points').read_bytes()
heptagon={10,11,12,13,14,15,32}
report=json.loads((HERE/'broad/manifest.json').read_bytes())
allpairs=set(combinations(range(33),2))
pairs=set()
for row in report['receipts']:
    d=tuple(row['deleted'])
    archive=HERE/'broad'/row['file']
    assert len(d)==2 and d in allpairs and d not in pairs
    assert digest(archive)==row['sha256']
    pairs.add(d)
assert len(pairs)==181
metadata={x['case']:x for x in map(json.loads,(other/'packing.jsonl').read_text().splitlines())}
cases=0
for r in map(json.loads,(other/'verified.jsonl').read_text().splitlines()):
    d=r['deletions']
    if d!=[13,20] and not(set(d)<=heptagon and len(d)==3):continue
    s=metadata[r['case'].split('.tar')[0]]
    assert s['sha256']==digest(other/'cases'/r['case'])
    assert r['lrat_check']==r['lrat_trim']=='VERIFIED'
    ps=set(combinations(d,2))
    assert pairs.isdisjoint(ps)
    pairs.update(ps);cases+=1
assert cases==8 and len(pairs)==203
easy={p for p in allpairs if set(p).isdisjoint(heptagon)}
assert pairs|easy==allpairs and pairs.isdisjoint(easy)
print('Verified coverage of all',len(allpairs),'pairs:',len(pairs),'by certificates,',len(easy),'preserving the original heptagon.')
