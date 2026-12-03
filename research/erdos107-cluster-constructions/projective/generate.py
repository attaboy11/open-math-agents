"""Build the chart atlas and regenerate all point-index witnesses and summary."""
from pathlib import Path
import hashlib
import json
import subprocess
import tempfile

here = Path(__file__).resolve().parent
records = here / 'records'
records.mkdir(exist_ok=True)
sources = sorted((here / 'points').glob('*.points'))
if len(sources) != 26:
    raise ValueError("expected 26 drawings")
entries = []
def digest(data):
    return hashlib.sha256(data).hexdigest()

with tempfile.TemporaryDirectory() as tmp:
    exe = Path(tmp) / 'atlas'
    subprocess.run(['c++', '-O3', '-std=c++17', here/'atlas.cpp', '-o', exe], check=True)
    for source in sources:
        output = subprocess.run([exe, source], stdout=subprocess.PIPE, check=True).stdout
        (records / (source.stem + '.txt')).write_bytes(output)
        rows = [tuple(map(int,line.split())) for line in output.splitlines()]
        entries.append(dict(name=source.stem, input_sha256=digest(source.read_bytes()),
                            records_sha256=digest(output), charts=len(rows),
                            clean_masks=[mask for mask, wit in rows if not wit]))
result = dict(drawings=len(entries), total_charts=sum(s['charts'] for s in entries),
              total_clean=sum(len(s['clean_masks']) for s in entries), entries=entries)
(here/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(result['drawings'], result['total_charts'], result['total_clean'])
for s in entries: print(s['name'], s['clean_masks'])
