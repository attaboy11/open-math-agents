"""Generate and check the six endpoint cases giving the N=12 universal upper bound."""
import argparse
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from bound import encode

HERE = Path(__file__).resolve().parent
CASES = [(0,0,'c12-00'), (1,0,'h12-10'), (1,1,'mirror12-11'),
         (2,0,'h12-20'), (2,1,'c12-21'), (3,0,'c12-30')]


def make_case(vs, base, left, right, name):
    clauses = list(base)
    n = 12
    inherited = name.startswith(('h12','mirror'))
    if inherited:
        for j in range(1,n-1):
            for b in range(5):
                f = sum(comb(5,h) for h in range(b+1))
                x_trigger = () if b==0 else (-vs[('x',j,b)],)
                y_trigger = () if b==0 else (-vs[('y',j,b)],)
                clauses.append((*x_trigger, vs[('sum_at_least',j,f+1)]))
                clauses.append((*y_trigger, -vs[('sum_at_least',j-1,33-f)]))
    endpoint_units = {}
    for direction, index, value in [('x',0,left),('y',n-1,right)]:
        for t in range(1,5):
            endpoint_units[vs[(direction,index,t)]] = t<=value
    clauses.extend((v if true else -v,) for v,true in sorted(endpoint_units.items()))
    if name=='mirror12-11':
        clauses.extend((-vs[('y',10,t)], vs[('x',1,t)]) for t in range(1,5))
    header = f'p cnf {len(vs)} {len(clauses)}\n'
    return (header + ''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode()


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--solver',type=Path)
    ap.add_argument('--checker',type=Path)
    ap.add_argument('--proof-dir',type=Path,help='read existing NAME.trim files from this directory')
    ap.add_argument('--temp-dir',type=Path)
    args=ap.parse_args()
    vs,base=encode(12,33)
    registry=json.loads((HERE/'cases12.json').read_bytes())
    for x,y,name in CASES:
        content=make_case(vs,base,x,y,name)
        assert sha256(content).hexdigest()==registry[name]['cnf_sha256']
        if args.checker is None:
            print(name,'formula digest verified')
            continue
        with TemporaryDirectory(dir=args.temp_dir) as directory:
            temp=Path(directory)
            cnf=temp/'input.cnf';cnf.write_bytes(content)
            if args.proof_dir:
                proof=args.proof_dir/(name+'.trim')
                assert sha256(proof.read_bytes()).hexdigest()==registry[name]['trimmed_sha256']
            else:
                if not args.solver:ap.error('supply a proof directory or a solver')
                proof=temp/'proof.lrat'
                sol=subprocess.run([args.solver,'-q','--lrat',cnf,proof],capture_output=True)
                assert sol.returncode==20 and b's UNSATISFIABLE' in sol.stdout
            check=subprocess.run([args.checker,cnf,proof],capture_output=True)
            assert check.returncode==20 and b's VERIFIED' in check.stdout
            print(name,'LRAT verified',flush=True)

if __name__=='__main__':main()
