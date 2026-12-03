"""Recheck the entire geometry, the earlier Ringel certificate, and the transfer at once."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

D=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--ringel-dir',type=Path,required=True)
p.add_argument('--lean',default='lean')
p.add_argument('--out',type=Path)
args=p.parse_args()
names=['Plucker','Ringel','High','Transfer','Audit']
files=[(args.ringel_dir if n in names[:2] else D)/(n+'.lean') for n in names]
imports={}; bodies=[]
for file in files:
    body=[]
    for line in file.read_text().splitlines(keepends=True):
        if line.startswith('import '):
            if line.split()[1] not in names:imports[line]=None
        else:body.append(line)
    bodies.append(''.join(body))
with TemporaryDirectory() as tmp:
    joined=Path(tmp)/'HighCertificate.lean';joined.write_text(''.join(imports)+'\n'+'\n'.join(bodies))
    fresh=monotonic()
    p=subprocess.run([args.lean,str(joined)],cwd=tmp,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=90)
    seconds=round(monotonic()-fresh,3)
    if p.returncode:raise SystemExit(p.stdout)
    output=p.stdout.strip().splitlines()
    intended=[l.split()[-1] for l in files[-1].read_text().splitlines() if l.startswith('#print axioms ')]
    for name,line in zip(intended,output,strict=True):
        expected=f"'{name}' depends on axioms: ["
        if not line.startswith(expected) or not line.endswith(']') or not set(line[len(expected):-1].split(', '))<={'propext','Classical.choice','Quot.sound'}:
            raise ValueError(line)
    data={'checked_at_utc':datetime.now(timezone.utc).isoformat(),
          'lean':subprocess.check_output([args.lean,'--version'],text=True).strip(),
          'pinned_mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','exit':p.returncode,
          'elapsed_seconds':seconds,'checked_sources':{f.name:sha256(f.read_bytes()).hexdigest() for f in files},
          'flattened_source_sha256':sha256(joined.read_bytes()).hexdigest(),'axiom_audit':output}
    if args.out:args.out.write_text(json.dumps(data,indent=2)+'\n')
    print(p.stdout,end='')
