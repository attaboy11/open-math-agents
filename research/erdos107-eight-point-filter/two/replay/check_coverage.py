"""Check the Fano line design and its exact archived geometry cases."""
import hashlib
from itertools import combinations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
H = (10, 11, 12, 13, 14, 15, 32)
blocks = {tuple(sorted(H[(i+j) % 7] for j in (0, 1, 3))) for i in range(7)}
records = [json.loads(line) for line in (ROOT/'verified.jsonl').read_text().splitlines()]
assert {tuple(r['deletions']) for r in records if len(r['deletions'])==3} == blocks
assert sorted(pair for block in blocks for pair in combinations(block,2)) == list(combinations(H,2))
packed = [json.loads(line) for line in (ROOT/'packing.jsonl').read_text().splitlines()]
assert len(records) == len(packed) == 12
for r in packed:
    data = (ROOT/'cases'/(r['case']+'.tar.xz')).read_bytes()
    assert hashlib.sha256(data).hexdigest() == r['sha256'] and len(data)==r['bytes']
for r in records:
    assert r['lrat_check'] == r['lrat_trim'] == 'VERIFIED'
assert sorted(r['deletions'] for r in records if len(r['deletions'])==5) == [[0,10,13,20,32]]
print('Twelve complete proof archives; seven tested triples cover the 21 pairs exactly once.')
