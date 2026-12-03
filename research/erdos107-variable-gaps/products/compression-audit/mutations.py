"""Run three deliberately corrupted copies; require the intended verification failures."""
from tempfile import TemporaryDirectory
from pathlib import Path
import argparse,json,subprocess,sys

p=argparse.ArgumentParser()
p.add_argument('--base',required=True,type=Path)
d=Path(__file__).resolve().parents[1];args=p.parse_args()
tests=[('clause-0.lrat','remove final empty clause','no proof of contradiction'),
       ('clause-1.cnf','flip guard flag in first parity clause','parity/flag polarity mismatch'),
       ('guarded.cnf','flip one embedded literal','embedded clauses or signs differ')]
report=[]
for name,description,error in tests:
    with TemporaryDirectory() as temp:
        view=Path(temp);source=d/name
        for f in list(d.glob('*.cnf'))+list(d.glob('*.lrat'))+[d/'lean',d/'small-clauses.json',d/'negative-signatures.txt']:
            if f!=source:(view/f.name).symlink_to(f)
        lines=source.read_text().splitlines()
        if name.endswith('.lrat'):lines.pop()
        else:
            i=505 if name=='clause-1.cnf' else -1
            terms=lines[i].split()
            j=-2 if name=='clause-1.cnf' else 0
            terms[j]=str(-int(terms[j]));lines[i]=' '.join(terms)
        (view/name).write_text('\n'.join(lines)+'\n')
        proc=subprocess.run([sys.executable,str(d/'compression-audit/check.py'),'--products',str(view),'--base',str(args.base.resolve())],capture_output=True,text=True)
        if not proc.returncode or error not in proc.stderr:raise RuntimeError((description,proc.returncode,proc.stderr[-500:]))
        report.append({'corruption':description,'caught':error})
print(json.dumps(report,indent=2))
