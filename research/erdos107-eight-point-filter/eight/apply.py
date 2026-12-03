"""Add the complete eight-label test on chosen increasing subsequences of labels."""
from itertools import combinations
import argparse,json
from pathlib import Path

HERE=Path(__file__).resolve().parent

def placements(n):
    for stride in range(1,(n-1)//7+1):
        for first in range(n-7*stride):
            yield tuple(first+j*stride for j in range(8))

def append(base,out,n,labels=None):
    rules=json.loads((HERE/'eight-rules.json').read_text())['rules']
    names={t:i for i,t in enumerate(combinations(range(n),3),1)}
    selected=list(placements(n)) if labels is None else [tuple(labels)]
    added=[]
    for path in selected:
        assert len(path)==8 and tuple(sorted(set(path)))==path and path[0]>=0 and path[-1]<n
        mapping=[names[t] for t in combinations(path,3)]
        for rule in rules:
            added.append([(-1 if v>0 else 1)*mapping[abs(v)-1] for v in rule['required']])
    with base.open('rb') as fi,out.open('wb') as fo:
        p,typ,nvar,nclause=fi.readline().split()
        assert p==b'p' and typ==b'cnf'
        fo.write(f'p cnf {int(nvar)} {int(nclause)+len(added)}\n'.encode())
        for row in fi:fo.write(row)
        for row in added:fo.write((' '.join(map(str,row))+' 0\n').encode())
    return dict(label_sets=len(selected),clauses_added=len(added),new_variables=0)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('base',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--points',type=int,default=33);p.add_argument('--labels',type=int,nargs=8)
    a=p.parse_args();print(json.dumps(append(a.base,a.output,a.points,a.labels)))
