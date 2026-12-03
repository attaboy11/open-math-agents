"""Run the full C++ census on the published rules, using a temporary executable."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import json
here=Path(__file__).resolve().parent
raw=json.loads((here/'eight-rules.json').read_bytes())
words=raw['tables'];rules=[r['required'] for r in raw['rules']]
inputs=f'{len(words)} {len(rules)}\n'+'\n'.join(words)+'\n'+''.join(' '.join(map(str,row))+' 0\n' for row in rules)
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'census'
    subprocess.run(['c++','-O3','-std=c++17',str(here/'census.cpp'),'-o',str(exe)],check=True)
    print(subprocess.check_output([str(exe)],input=inputs,text=True),end='')
