"""Reconstruct every sufficient geometric hypothesis and verify a compact LRAT proof."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile
from audit_multi import audit

base=Path(__file__).resolve().parent
default_checker='/workspace/scratch/full107-geometry/review/lrat-check'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def literals(row):return tuple(sorted(map(int,row.split()[:-1])))
def audited(folder,encoder,geom,checker):
    d=folder
    meta=json.loads((d/'result.json').read_text())
    P=(base/'compact.points').read_text().splitlines()
    assert digest(base/'compact.points')=='97bd48fd4bf84e38ce1e5273d08ccd8560276e64fcc17b72840c9bac8b72ffc2'
    assert meta['points_sha256']==digest(base/'compact.points')
    assert len(meta['deleted'])==meta['added_points']==2 and meta['old_points']==31
    D=set(meta['deleted']);assert len(D)==2 and D<=set(range(33))
    (d/'core.points').write_text(''.join(row+'\n' for i,row in enumerate(P) if i not in D))
    subprocess.run([encoder,d/'core.points',d/'one.cnf'],check=True,capture_output=True)
    subprocess.run([geom,d/'core.points',d/'one.cnf'],check=True,capture_output=True)
    subprocess.run([sys.executable,base/'export-case.py',d],check=True)
    audit(d)
    with (d/'trim.cnf').open() as f:
        label,fmt,vars,count=f.readline().split();assert label=='p' and fmt=='cnf'
        needed={literals(row) for row in f}
    assert needed and int(count)>=len(needed) and int(vars)==meta['gates']
    with (d/'proof.cnf').open() as f:
        next(f)
        for line in f:
            needed.discard(literals(line))
    assert not needed
    v=subprocess.run([checker,d/'trim.cnf',d/'trim.lrat'],capture_output=True,text=True,check=True)
    assert 'c VERIFIED' in v.stdout.splitlines()

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('cert',nargs='+',type=Path)
    parser.add_argument('--encoder',default=str(base.parent/'encode'));parser.add_argument('--geometry',default=str(base.parent/'independent'))
    parser.add_argument('--lrat-check',default=os.environ.get('LRAT_CHECK',default_checker))
    args=parser.parse_args()
    for p in args.cert:
        with tempfile.TemporaryDirectory() as tmp,zipfile.ZipFile(p) as f:
            for n in ('result.json','origin.jsonl','trim.cnf','trim.lrat'):
                (Path(tmp)/n).write_bytes(f.read(n))
            audited(Path(tmp),args.encoder,args.geometry,args.lrat_check)
        print('verified',p)
if __name__=='__main__': main()
