"""Replay the Lean minimum and prime hypotheses using the caller's Mathlib environment."""
import os
from pathlib import Path
import subprocess
import tempfile
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ.get('LEAN_PATH',''))
    lean=os.environ.get('LEAN_BIN','lean')
    sources=[here.parent/'algebra'/'Normalization.lean']+[here/(s+'.lean') for s in ['Semantics',*(f'Cases{i}' for i in range(8)),'Record','PrimeScope','Minimum54']]
    for src in sources:
        subprocess.run([lean,'-j1','-o',str(Path(tmp)/(src.stem+'.olean')),src.name],cwd=src.parent,env=env,check=True)
