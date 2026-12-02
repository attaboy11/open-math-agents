"""Rebuild the exact registered A104624 statement and both complete proofs in isolation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import perf_counter
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
STATEMENT = 'OMAStatements/S_oeis_a104624.lean'
NAMES = [STATEMENT,'QuadraticSeries.lean','Original.lean','Replacement.lean','Audit.lean']

def sha256(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def shell(args,**kwargs):
    return subprocess.run(args, text=True, capture_output=True, **kwargs)

def split_key(source):
    start = source.index(' := by\n',source.index('theorem key ')) + len(' := by\n')
    end = source.index('\ntheorem keyC',start)
    return source[:start],source[start:end],source[end:]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--mathlib',type=Path,required=True,help='checkout with its .lake/build and package oleans')
    ap.add_argument('--lean',type=Path,required=True,help='Lean 4.33.1 binary')
    ap.add_argument('--output',type=Path,default=HERE/'receipt.json')
    args = ap.parse_args()
    lean = args.lean.resolve()
    mathlib = args.mathlib.resolve()
    original = split_key((HERE/'Original.lean').read_text())
    new = split_key((HERE/'Replacement.lean').read_text())
    assert new[0]==original[0].replace('import OMAStatements.S_oeis_a104624','import OMAStatements.S_oeis_a104624\nimport QuadraticSeries')
    assert new[2]==original[2]
    assert 'QuadraticSeries.ode' in new[1]
    assert sha256(HERE/STATEMENT)=='1a97258a2cf59672e70e507ce9b0f35a9d99840f6a8fd3bd25c5dfccb9c22219'
    assert sha256(HERE/'Original.lean')=='188abdf39f1d11629f0868d3370d34d74e563226e00da952158f87848e5549d9'
    receipt={'utc':datetime.now(timezone.utc).isoformat(),'lean':shell([lean,'--version'],check=True).stdout.strip(),
        'mathlib_commit':shell(['git','-C',mathlib,'rev-parse','HEAD'],check=True).stdout.strip(),
        'sha256':{name:sha256(HERE/name) for name in NAMES},
        'key_body_lines':{'original':len(original[1].splitlines()),'replacement':len(new[1].splitlines())},
        'all_other_declarations_preserved':True,'runs':[]}
    assert '4.33.1' in receipt['lean']
    with tempfile.TemporaryDirectory() as d:
        out=Path(d)
        (out/'OMAStatements').mkdir()
        for name in NAMES: shutil.copy(HERE/name,out/name)
        paths=[out,mathlib/'.lake/build/lib/lean',*sorted((mathlib/'.lake/packages').glob('*/.lake/build/lib/lean'))]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in paths))
        for name in [STATEMENT,'QuadraticSeries.lean','Original.lean','Replacement.lean','Audit.lean']:
            args_for_lean=['-o',name[:-5]+'.olean',name] if name!='Audit.lean' else [name]
            start=perf_counter()
            r=shell([lean,*args_for_lean],cwd=out,env=env)
            text=r.stdout+r.stderr
            assert r.returncode==0, (name,text)
            if name=='Audit.lean':
                for theorem in ['A104624Aux.key','OMA.solution']:
                    assert f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in text
            receipt['runs'].append({'name':name,'exit':r.returncode,'wall_seconds':round(perf_counter()-start,3),'output':text.strip()})
            print(name,receipt['runs'][-1]['wall_seconds'],text.rstrip(),flush=True)
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')

if __name__=='__main__':
    main()
