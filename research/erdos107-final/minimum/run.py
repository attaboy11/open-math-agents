from pathlib import Path
import json,subprocess
from concurrent.futures import ThreadPoolExecutor
d=Path(__file__).resolve().parent
def run(row):
 result=subprocess.run([str(d/'count')],text=True,input=' '.join(map(str,row['heights'])),capture_output=True,check=True)
 m,x,y,z,probes,sixes=map(int,result.stdout.split())
 out=dict(name=row['name'],minimum=m,point=[x,y,z],probes=probes,old_convex_sixes=sixes)
 (d/(row['name']+'.json')).write_text(json.dumps(out)+'\n')
 print(row['name'],m,flush=True);return out
seeds=[r for f in ('mutations.json','seeds.json') for r in json.loads((d.parent/f).read_text())['seeds']]
seeds.sort(key=lambda r:r['name']!='walk-7')
with ThreadPoolExecutor(4) as pool: results=list(pool.map(run,seeds))
(d/'results.json').write_text(json.dumps(results,indent=2)+'\n')
