"""Verify all encoded input words and learned rows directly in the submitted Lean text."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from codec9 import extracted
from independent_sat import packet
from review_scout import review
import argparse,json
p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('--dag',type=Path)
args=p.parse_args();source=args.source.read_bytes();words,rows=extracted(source.decode())
tnum={v:i+1 for i,v in enumerate(sorted(combinations(range(9),3),key=lambda x:x[::-1]))}
qnum={v:i+85 for i,v in enumerate(sorted(combinations(range(9),4),key=lambda x:x[::-1]))}
premises=[]
for w in words:
    pent=bool(w&16);v=tuple((w>>(5+4*i))&15 for i in range(5 if pent else 4))
    if pent:
        lits=[-qnum[q] for q in combinations(v,4)]
    else:
        bits=tuple(bool(w&(1<<i)) for i in range(4))
        lits=[(-1 if b else 1)*tnum[k] for k,b in zip(combinations(v,3),bits)]
        if packet(bits):lits.append(qnum[v])
    premises.append(dict(origin=w,lits=lits))
if args.dag is not None:
    dag=json.loads(args.dag.read_bytes())
    assert rows==dag['rows'] and premises==dag['premises']
assert 'theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R3.H1' in source.decode()
print(json.dumps(dict(source_sha256=sha256(source).hexdigest(),**review(premises,rows)),indent=2))
