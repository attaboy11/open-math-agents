"""Replay the mathematical lemmas in isolation on the pinned Lean toolchain."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

p=argparse.ArgumentParser()
p.add_argument('--lean',default='lean')
p.add_argument('--dependencies',default=os.environ.get('LEAN_PATH',''))
args=p.parse_args()
root=Path(__file__).resolve().parent
files=['Normalization','FirstSquare','SecondSquare','SquareGuards','Boundary']
logs={}
with tempfile.TemporaryDirectory() as tmp:
    env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+args.dependencies)
    for name in files:
        source=root/(name+'.lean')
        run=subprocess.run([args.lean,'-o',str(Path(tmp)/(name+'.olean')),source.name],cwd=root,env=env,capture_output=True,text=True)
        if run.returncode:raise RuntimeError(run.stdout+run.stderr)
        axioms=re.findall(r"depends on axioms: \[([^\]]*)\]",run.stdout)
        assert axioms and all(set(map(str.strip,a.split(',')))<={'propext','Classical.choice','Quot.sound'} for a in axioms)
        logs[name]=dict(sha256=sha256(source.read_bytes()).hexdigest(),audit=run.stdout.strip())
print(json.dumps(logs,indent=2))
