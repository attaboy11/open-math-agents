import json
from pathlib import Path
from sys import argv
p=Path(argv[1])
clauses={}
for l in open(p.with_suffix('.cnf')):
    if l[0] in 'pc': continue
    a=list(map(int,l.split())); assert a.pop()==0
    clauses[len(clauses)+1]=a
rows=references=0; last=None
for l in open(p.with_suffix('.lrat')):
    t=l.split()
    if t[1]=='d':
        for k in t[2:-1]: clauses.pop(int(k),None)
        continue
    xs=list(map(int,t)); z=xs.index(0)
    i=xs[0]; clause=xs[1:z]; hints=xs[z+1:-1]
    assert xs[-1]==0 and min(hints)>0
    val=set(-v for v in clause)
    for h in hints:
        residual=[w for w in clauses[h] if -w not in val]
        if not residual:break
        assert len(residual)==1 and residual[0] not in val
        val.add(residual[0])
    else: raise ValueError(('no conflict',i))
    clauses[i]=clause;last=(i,clause);rows+=1;references+=len(hints)
assert last[1]==[]
print(json.dumps(dict(derived=rows,references=references,empty_row=last[0])))
