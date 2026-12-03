"""Run bounded paired CaDiCaL searches in alternating order; timings are machine-specific."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,json,hashlib,re,subprocess,time
from apply import append
HERE=Path(__file__).resolve().parent
p=argparse.ArgumentParser(); p.add_argument('base',type=Path);p.add_argument('solver',type=Path)
p.add_argument('--out',type=Path,default=HERE/'paired.json');p.add_argument('--budget',type=int,default=10000)
a=p.parse_args()
with TemporaryDirectory() as d:
    full=Path(d)/'filtered.cnf';sizing=append(a.base,full,33)
    formulas={'prior':a.base,'eight':full}
    result=dict(sizing=sizing,conflict_budget=a.budget,solver=subprocess.check_output([str(a.solver),'--version'],text=True).strip(),
                hashes={k:hashlib.sha256(v.read_bytes()).hexdigest() for k,v in formulas.items()},trials=[])
    for i,seed in enumerate([107,19,263]):
        for name in (('prior','eight') if i%2==0 else ('eight','prior')):
            start=time.monotonic()
            proc=subprocess.run([str(a.solver),'--seed='+str(seed),'-c',str(a.budget),str(formulas[name])],
                                capture_output=True,text=True,timeout=120)
            status={0:'UNKNOWN',10:'SAT',20:'UNSAT'}[proc.returncode]
            values={}
            for k in ('conflicts','decisions','propagations'):
                m=re.search(r'^c\s+'+k+r':\s+(\d+)',proc.stdout,re.M)
                if m:values[k]=int(m.group(1))
            result['trials'].append(dict(seed=seed,formula=name,status=status,elapsed=round(time.monotonic()-start,3),**values))
            a.out.write_text(json.dumps(result,indent=2)+'\n')
            print(result['trials'][-1],flush=True)
