"""Compare to every previously certified clean affine chart of both historical seeds."""
from pathlib import Path
import argparse,json,subprocess
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('scores',type=Path)
p.add_argument('old',type=Path,help='Path to the earlier erdos107-heptagon archive')
p.add_argument('output',type=Path)
a=p.parse_args()
archive=a.old
pairs=(archive/'projective/independent/atlas-results.txt').read_text()
r=json.loads((archive/'alternate/independent/receipt.json').read_text())
old_heights=(archive/'heights.txt').read_text().split()
alt_heights=json.loads((archive/'alternate/seed.json').read_text())
alts='\n'.join(f"{e['deleted']} {e['chart_mask']}" for e in r['backgrounds'])
old_rows=[]
for name,plist,y in [('original',pairs,old_heights),('alternate',alts,alt_heights)]:
    data=' '.join(map(str,y))+'\n'+plist+'\n'
    res=subprocess.run([root/'chart_counts'],input=data,text=True,capture_output=True,check=True)
    for line in res.stdout.splitlines():
        row=list(map(int,line.split()))
        assert row[-1]==0
        old_rows.append([name,*row])
data=json.loads(a.scores.read_text())
for result in data['seeds']:
    counts=result['convex_counts_4_to_7']
    result['old_clean_chart_matches']=[r[:3] for r in old_rows if r[3:]==counts]
    print(result['name'],','.join(map(str,counts)),len(result['old_clean_chart_matches']))
print('old chart count and distinct fingerprints',len(old_rows),len({tuple(r[3:]) for r in old_rows}))
data['old_clean_charts']=old_rows
a.output.write_text(json.dumps(data,indent=2)+'\n')
