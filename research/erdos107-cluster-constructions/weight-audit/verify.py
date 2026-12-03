"""Replay integer examples and optionally verify or regenerate exact UNSAT certificates."""
import argparse
from itertools import combinations
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory
from bound import encode

HERE=Path(__file__).resolve().parent


def check_witness(record):
    n=record['n']
    points=record['points']
    x,y=record['X'],record['Y']
    assert len(points)==len(x)==len(y)==n and all(isinstance(z,int) and z>=0 for z in x+y)
    assert all(points[i][0]<points[i+1][0] for i in range(n-1))
    orient={}
    for a,b,c in combinations(range(n),3):
        (a0,a1),(b0,b1),(c0,c1)=(points[z] for z in (a,b,c))
        d=(b0-a0)*(c1-a1)-(b1-a1)*(c0-a0)
        assert d, (n,a,b,c)
        orient[a,b,c]=1 if d>0 else -1
    concave=[]
    for a,b,c,d in combinations(range(n),4):
        circuit=orient[b,c,d]-orient[a,c,d]+orient[a,b,d]-orient[a,b,c]
        if abs(circuit)==2:concave.append(sum(1<<i for i in (a,b,c,d)))
    assert all(xi+yi<=6 for xi,yi in zip(x,y))
    for mask in range(1,1<<n):
        if mask.bit_count()<2 or any((mask&q)==q for q in concave):continue
        first=(mask&-mask).bit_length()-1
        last=mask.bit_length()-1
        assert x[first]+y[last]+mask.bit_count()<=6
    score=sum(comb(5,h) for h in range(x[0]+1))+sum(comb(5,h) for h in range(y[-1]+1))
    score+=sum(comb(a+b,a) for a,b in zip(x[1:-1],y[1:-1]))
    assert score==record['score']==32


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--checker',type=Path,help='path to lrat-trim')
    ap.add_argument('--solver',type=Path,help='path to CaDiCaL 2.1.2')
    ap.add_argument('--min',type=int,default=2)
    ap.add_argument('--max',type=int,default=12)
    ap.add_argument('--proof-dir',type=Path,default=HERE/'certs')
    ap.add_argument('--temp-dir',type=Path)
    args=ap.parse_args()
    data=json.loads((HERE/'bounds.json').read_bytes())
    for model in json.loads((HERE/'witnesses.json').read_bytes()):check_witness(model)
    print('Exact coordinate and weight witnesses verified for all N=2..13.',flush=True)
    assert 2<=args.min<=args.max<=12
    for n in range(args.min,args.max+1):
        entry=data[str(n)]
        variables,rows=encode(n,33)
        content=(f'p cnf {len(variables)} {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows)).encode()
        assert sha256(content).hexdigest()==entry['cnf_sha256']
        if args.checker is None:
            print(n,'formula digest verified')
            continue
        with TemporaryDirectory(dir=args.temp_dir) as tmp:
            cnf=Path(tmp)/'problem.cnf';proof=Path(tmp)/'proof.lrat'
            cnf.write_bytes(content)
            packed=args.proof_dir/f'n{n:02}.blrat.zst'
            if packed.is_file():
                with proof.open('wb') as out:subprocess.run(['zstd','-qd','-c',str(packed)],stdout=out,check=True)
                assert sha256(proof.read_bytes()).hexdigest()==entry['trimmed_sha256']
            else:
                if not args.solver:ap.error(f'for N={n} supply --solver or an existing --proof-dir with the trace')
                sol=subprocess.run([args.solver,'-q','--lrat',cnf,proof],capture_output=True)
                assert sol.returncode==20 and b's UNSATISFIABLE' in sol.stdout
            check=subprocess.run([args.checker,cnf,proof],capture_output=True)
            assert check.returncode==20 and b's VERIFIED' in check.stdout
            print(n,'LRAT verified',flush=True)

if __name__=='__main__':main()
