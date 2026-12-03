"""Find a short positive-product certificate from the full set of valid identities."""
import argparse
from itertools import combinations
from math import lcm
import json
from pathlib import Path
import random
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
from sympy import Matrix
from gap_order import area_rows,check_obstruction

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--input",type=Path,default=here/"ringel-input.json")
parser.add_argument("--seed-certificate",type=Path,default=here/"ringel-plucker.json")
parser.add_argument("--out",type=Path,default=Path("best.json"))
args=parser.parse_args()
args.out.parent.mkdir(parents=True,exist_ok=True)
inp=json.loads(args.input.read_text())
signs=dict(zip(combinations(range(9),3),inp['signs']))
constraints={r:k for r,k in area_rows(9,signs).items() if k[0]=='plucker'}
rows=list(constraints)
names=sorted(signs);index={t:i for i,t in enumerate(names)}
mat=np.zeros((len(rows),len(names)),dtype=np.int16)
for k,(plus,minus) in enumerate(rows):
    for t in plus:mat[k,index[t]]+=1
    for t in minus:mat[k,index[t]]-=1
A=csr_matrix(mat.T)
seed=json.loads(args.seed_certificate.read_text())
def key(term):return (tuple(tuple(t) for t in term['greater']),tuple(tuple(t) for t in term['less']))
old=[rows.index(key(term)) for term in seed['terms']]
rng=random.Random(107)
order=old+rng.sample(range(len(rows)),len(rows))
best=(10**5,10**6,10**6)
for pivot in order[:280]:
    bounds=[(0,None)]*len(rows);bounds[pivot]=(1,1)
    result=linprog(np.ones(len(rows)), A_eq=A,b_eq=np.zeros(len(names)),bounds=bounds,method='highs')
    if not result.success:continue
    support=np.flatnonzero(result.x>1e-8)
    if len(support)>best[0]:continue
    basis=Matrix(mat[support].T).nullspace()
    if len(basis)!=1:continue
    vector=basis[0];multiple=lcm(*(int(t.q) for t in vector))
    weights=[int(multiple*t) for t in vector]
    if weights[0]<0:weights=[-w for w in weights]
    chosen=[rows[i] for i in support]
    assert check_obstruction(chosen,weights)
    score=(len(support),sum(weights),len({u for r in chosen for pair in r for u in pair}))
    if score>=best:continue
    best=score
    report={'n':9,'result':'impossible','system':'plucker','terms':[
        {'why':constraints[row], 'greater':row[0], 'less':row[1], 'weight':w} for row,w in zip(chosen,weights)]}
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print('certificate measures',score,flush=True)
