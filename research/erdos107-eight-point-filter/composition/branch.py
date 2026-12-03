"""Compare the previous and enlarged encoding on a specified partial 33-point assignment."""
from pathlib import Path
from itertools import combinations
import argparse,json,time,hashlib,subprocess,tempfile
from compose import triples

HERE=Path(__file__).resolve().parent

def select(witness,portfolio):
    seed=witness['ringel_seed']['ringel']
    eligible=[(len(r['required']),i,r) for i,r in enumerate(portfolio['rules']) if all((seed[abs(v)-1]=='+')==(v>0) for v in r['required'])]
    length,idx,rule=min(eligible)
    return idx,rule

def main():
    args=argparse.ArgumentParser()
    args.add_argument('guarded',type=Path); args.add_argument('portfolio',type=Path)
    args.add_argument('solver',type=Path);args.add_argument('--budget',type=int,default=5000)
    args=args.parse_args()
    data=json.loads((HERE/'n32.json').read_text()); idx,r=select(data,json.loads(args.portfolio.read_text()))
    labs=data['nonrealizable_subsequence']
    ids={t:i for i,t in enumerate(triples(33),1)};nine=triples(9)
    units=[(1 if v>0 else -1)*ids[tuple(labs[j] for j in nine[abs(v)-1])] for v in r['required']]
    result={'rule_number_zero_based':idx,'rule':r,'labels':labs,'root_orientation_units':units,'budget':args.budget,'seed':107}
    base=args.guarded.read_bytes();result['previous_encoding_sha256']=hashlib.sha256(base).hexdigest()
    h, old=base.split(b'\n',1); _,_,nvar,nclauses=h.split()
    for variant in ('previous','with_one_extra_clause'):
        with tempfile.TemporaryDirectory() as t:
            t=Path(t); formula=t/'branch.cnf'
            clauses=[[u] for u in units]
            if variant!='previous':clauses.append([-u for u in units])
            newh=f"p cnf {int(nvar)} {int(nclauses)+len(clauses)}\n".encode()
            formula.write_bytes(newh+old+''.join(' '.join(map(str,c))+' 0\n' for c in clauses).encode())
            cmd=[str(args.solver),'--seed=107','-c',str(args.budget),str(formula)]
            start=time.monotonic();run=subprocess.run(cmd,capture_output=True,text=True,timeout=55)
            status={0:'UNKNOWN',10:'SAT',20:'UNSAT'}[run.returncode]
            result[variant]=dict(status=status,elapsed_seconds=round(time.monotonic()-start,3))
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
