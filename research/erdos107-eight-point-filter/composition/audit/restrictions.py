"""Count all exact eight/nine signatures, short-clause hits, and overlaps in n32."""
from pathlib import Path
from hashlib import sha256
import json
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
DATA=HERE.parent.parent
paths=[HERE.parent/'n32.json', DATA/'eight'/'eight-rules.json', DATA/'orbits'/'tables.txt']
for p in paths:
    print(p.name, sha256(p.read_bytes()).hexdigest(), flush=True)
model=json.loads(paths[0].read_bytes())
eight=json.loads(paths[1].read_bytes())
nine=[line.split()[0] for line in paths[2].read_text().splitlines()]
assert len(set(eight['tables']))==96 and len(set(nine))==7464
lines=[model['listed_signs_lex'],str(len(eight['tables'])),*eight['tables'],str(len(nine)),*nine,str(len(eight['rules']))]
for x in eight['rules']:
    row=x['required']
    lines.append(' '.join(map(str,[len(row),*row])))
with TemporaryDirectory() as td:
    binary=Path(td)/'check'
    subprocess.run(['c++','-std=c++17','-O3',str(HERE/'restrictions.cpp'),'-o',str(binary)],check=True)
    subprocess.run([binary],input='\n'.join(lines)+'\n',text=True,check=True)

# Cross-check all extensions of the two hits without the C++ trie or subset-ranking code.
from itertools import combinations
from collections import Counter

triples=dict(zip(combinations(range(32),3),model['listed_signs_lex']))
def signature(labels):
    return ''.join(triples[t] for t in combinations(labels,3))

small=[(0,1,2,4,x,7,8,9) for x in (5,6)]
large={tuple(sorted(row+(x,))) for row in small for x in range(32) if x not in row}
assert len(large)==47
for row,expected in zip(small,(41,40)):
    s=signature(row)
    assert eight['tables'].index(s)==expected
    ids=[i for i, rule in enumerate(eight['rules'])
         if all((s[abs(lit)-1]=='+')==(lit>0) for lit in rule['required'])]
    print('verified_eight',row,'table',expected,'compressed_rules',ids)
orbit={row:i for i,row in enumerate(nine)}
counts=Counter(orbit.get(signature(w),-1) for w in large)
assert counts=={-1:1,2665:1,2680:1,2997:6,3078:6,3115:16,3126:16}
both=tuple(sorted(set(small[0])|set(small[1])))
assert both in large and signature(both) not in orbit
print('both_eights_outside_nine_orbit',both)
