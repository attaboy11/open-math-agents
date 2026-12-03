"""Discover and independently verify the two-point counterexample exclusions."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
import json,os,sys,shutil,subprocess,tempfile,zipfile
from pathlib import Path
from replay import base,default_checker,literals,audited,digest
import multi
HEPT={10,11,12,13,14,15,32}
solver='/home/agent/.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical'
trimmer='/workspace/scratch/green14-120/lrat-trim/lrat-trim'
def checked(command,rc):
    r=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=40)
    assert r.returncode==rc,(command,r.returncode,r.stdout[-150:])
    return r.stdout.decode()
def solve(pair):
    a,b=pair;target=base/'certs'/f'{a:02}-{b:02}.zip'
    if target.exists():return (*pair,'present',target.stat().st_size)
    with tempfile.TemporaryDirectory(prefix='es107pair-',dir='/dev/shm') as t:
        w=Path(t); multi.root=w; multi.encoder=base.parent/'encode'
        with (w/'discovery.log').open('w') as log,redirect_stdout(log):
            multi.run(base/'compact.points',pair,50,180000)
        d=w/('compact-d'+'-'.join(map(str,pair)))
        raw=json.loads((d/'result.json').read_text())
        if raw['solver']!='UNSAT':return (*pair,raw['solver'],0)
        dnf=d/'proof.cnf';pr=d/'proof.lrat';small=d/'trim.cnf';sp=d/'trim.lrat'
        checked([solver,'-q','--no-binary','--lrat',dnf,pr],20)
        assert 's VERIFIED' in checked([trimmer,'-a',dnf,pr,sp,small],20).splitlines()
        checked([solver,'-q','--no-binary','--lrat',small,sp],20)
        assert 's VERIFIED' in checked([trimmer,'--no-trim',small,sp],20).splitlines()
        # Retain provenance only for lazy premises actually used in this refutation.
        with small.open() as f:
            next(f);needed={literals(line) for line in f}
        selected=[]
        for ln in (d/'origin.jsonl').read_text().splitlines():
            row,why=json.loads(ln)
            if tuple(sorted(row)) in needed:selected.append(ln)
        (d/'origin.jsonl').write_text(''.join(v+'\n' for v in selected))
        raw['discovered_cuts']=raw['lazy_clauses'];raw['lazy_clauses']=len(selected)
        (d/'result.json').write_text(json.dumps(raw,indent=2)+'\n')
        with (w/'audit.log').open('w') as log,redirect_stdout(log):
            audited(d,base.parent/'encode',base.parent/'independent',default_checker)
        staging=target.with_suffix('.part')
        with zipfile.ZipFile(staging,'w',zipfile.ZIP_DEFLATED,compresslevel=4) as z:
            for name in ('result.json','origin.jsonl','trim.cnf','trim.lrat'):
                z.write(d/name,name)
        staging.replace(target)
        return (*pair,'verified',target.stat().st_size)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=2);p.add_argument('--limit',type=int,default=181);args=p.parse_args()
    pairs=[sorted([h,j]) for j in range(33) if j not in HEPT for h in sorted(HEPT) if (h,j)!=(13,20)]
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for res in ex.map(solve,pairs[:args.limit]):print(*res,flush=True)
