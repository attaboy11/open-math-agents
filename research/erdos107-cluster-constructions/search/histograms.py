"""An independent interval count of every affine insertion cell on each selected background."""
from pathlib import Path
import json,subprocess
here=Path(__file__).resolve().parent
rows=[]
for info in json.loads((here/'results.json').read_text()):
    name=info['name'];points=(here/f'core-{name}.points').read_bytes()
    lines=subprocess.check_output([here/'distribution'],input=points).decode().splitlines()
    hist={}
    for row in lines:
        a,b=row.split()
        if a=='visits':vis=int(b)
        else:hist[int(a)]=int(b)
    assert min(hist)==info['minimum'] and sum(hist.values())==info['distinct_affine_cells'] and vis==info['edge_side_visits']
    rows.append(dict(name=name,minimum=min(hist),max_heptagons=max(hist),minimizing_cells=hist[min(hist)],distinct_cells=sum(hist.values())))
    (here/'cell-check.json').write_text(json.dumps(rows,indent=2)+'\n')
    print(name,hist[min(hist)],flush=True)
