"""Independent geometry and positive-RUP check for an H3 certificate."""
from pathlib import Path
from itertools import combinations, product
from hashlib import sha256
import json,sys


def audit(stem):
    manifest=Path(stem+'.json');data=json.loads(manifest.read_text());tri=data['triples'];assert tri==list(map(list,combinations(range(16),3)))
    enc={tuple(v):i+1 for i,v in enumerate(tri)}
    units=[[(6,7,8)],[(7,8,9)],[(0,1,2),(1,2,3),(2,3,4)],[(11,12,13),(12,13,14),(13,14,15)],[(4,5,6),(9,10,11)],[(4,5,6)],[(9,10,11)],[(5,7,8)]]
    expected=[]
    for item in data['clauses']:
        lits=item['lits']; name,q,*args=item['origin']
        if name=='packet':
            packet=list(combinations(q,3));assert list(q)==sorted(set(q)) and len(q)==4
            assert set(abs(x) for x in lits)<=set(enc[t] for t in packet)
            for a,b,c,d in product([False,True],repeat=4):
                if (a==b==c) or (a==b and c==d) or (b==c==d):
                    at=dict(zip([enc[t] for t in packet],(a,b,c,d)));assert any(at[abs(v)]==(v>0) for v in lits)
        elif name in ('cup5','cap6'):
            assert len(q)==(5 if name=='cup5' else 6) and list(q)==sorted(set(q));assert set(lits)=={(-1 if name=='cup5' else 1)*enc[tuple(q[i:i+3])] for i in range(len(q)-2)}
        elif name=='mixed44':
            a,b,x,y,u,v=q;assert a<x<y<b and a<u<v<b
            assert set(lits)=={-enc[a,x,y],-enc[x,y,b],enc[a,u,v],enc[u,v,b]}
        elif name=='mixed35':
            a,b,x,u,v,w=q;assert a<x<b and a<u<v<w<b
            assert set(lits)=={-enc[a,x,b],enc[a,u,v],enc[u,v,w],enc[v,w,b]}
        else:
            assert name=='assumption' and set(lits)=={enc[t] for t in units[args[0]]}
        expected.append(lits)
    cnf=Path(stem+'.cnf');lines=cnf.read_text().splitlines();assert lines[0]==f'p cnf 560 {len(expected)}'
    clauses=[None]+[list(map(int,l.split()))[:-1] for l in lines[1:]];assert clauses[1:]==expected
    lrat=Path(stem+'.lrat');nsteps=nhints=0
    for line in lrat.open():
        rec=list(map(int,line.split()));i=rec[0];k=rec.index(0,1);c=rec[1:k];refs=rec[k+1:-1]
        assert rec[-1]==0 and i==len(clauses) and refs and all(0<j<i for j in refs)
        assignment={abs(v):v<0 for v in c};assert not any(assignment[abs(v)]==(v>0) for v in c)
        for j in refs:
            h=clauses[j];assert not any(assignment.get(abs(l))==(l>0) for l in h)
            remain=set(l for l in h if abs(l) not in assignment)
            if not remain:break
            assert len(remain)==1;lit=remain.pop();assignment[abs(lit)]=lit>0
        else:raise ValueError(f'no conflict at learned clause {i}')
        clauses.append(c);nsteps+=1;nhints+=len(refs)
    assert clauses[-1]==[]
    return {'result':'UNSAT','premises':len(expected),'RUP_steps':nsteps,'positive_hints':nhints,'source_sha256':{f.name:sha256(f.read_bytes()).hexdigest() for f in [manifest,cnf,lrat]}}

if __name__=='__main__':print(json.dumps(audit(sys.argv[1]),indent=2))
