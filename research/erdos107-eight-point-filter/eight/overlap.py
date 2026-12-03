"""Compare the eight-label marked obstructions with the nine-label projective orbit."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
p=Path(__file__).resolve().parent
eight=set(json.loads((p/'eight-rules.json').read_text())['tables'])
rows=[l.split()[0] for l in (p.parent/'orbits/tables.txt').read_text().splitlines()]
ts=list(combinations(range(9),3))
keep=[[i for i,t in enumerate(ts) if m not in t] for m in range(9)]
hist=Counter();examples={}
for row in rows:
    count=sum(''.join(row[i] for i in column) in eight for column in keep)
    hist[count]+=1
    examples.setdefault(count,row)
W=json.loads((p.parent/'composition/n32.json').read_text());S=dict(zip(combinations(range(32),3),W['listed_signs_lex']))
union=(0,1,2,4,5,6,7,8,9)
table=''.join(S[t] for t in combinations(union,3))
assert table not in set(rows)
bad=[list(set(union)-{union[i]}) for i,inds in enumerate(keep) if ''.join(table[j] for j in inds) in eight]
assert len(bad)==2 and sum(hist.values())==7464
print(json.dumps(dict(nine_orbit_by_count_of_forbidden_eights=dict(sorted(hist.items())),examples_by_count=examples,
    outside_orbit=dict(labels=union,signs=table,forbidden_eights=[sorted(t) for t in bad])),indent=2))
