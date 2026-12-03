"""Check every possible insertion for each selected fixed background."""
from pathlib import Path
import json,subprocess
root=Path(__file__).resolve().parent
order=sorted([(int(h),a) for a,h in [x.split() for x in (root/'selection.tsv').read_text().splitlines()]])
results=[]
for nhex,a in order:
    pts=(root/f'core-{a}.points').read_bytes()
    sweep=subprocess.run([root/'sweep'],input=pts,capture_output=True,check=True)
    (root/'receipts'/f'{a}-coverage.txt').write_bytes(sweep.stdout)
    values={line.split()[0]:line.split()[1:] for line in sweep.stdout.decode().splitlines()}
    if 'candidate' in values:
        print('UNCOVERED',a,values['candidate'],flush=True);break
    assert int(values['summary'][0])==nhex and values['summary'][-1]=='1'
    vals=subprocess.check_output([root/'all_cells'],input=pts).decode().split()
    v,x,y,z,vis,h=map(int,vals);assert v>=1 and h==nhex and vis==int(values['summary'][1])
    data=dict(name=a,minimum=v,point=[x,y,z],hexagons=h,distinct_affine_cells=int(values['cells'][0]),edge_side_visits=vis)
    P=[tuple(map(int,r.split())) for r in pts.decode().splitlines()]
    orderfile=root/'receipts'/f'{a}-minimizer.points'
    orderfile.write_text(''.join(f'{u*z} {w*z}\n' for u,w in P)+f'{x} {y}\n')
    audit=json.loads(subprocess.check_output(['python',root/'verify33.py',orderfile]))
    assert audit['counts'][7]==v
    data['direct_audit']=audit
    results.append(data);(root/'results.json').write_text(json.dumps(results,indent=2)+'\n')
    print(a,v,data['distinct_affine_cells'],flush=True)
