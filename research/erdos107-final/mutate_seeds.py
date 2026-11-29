from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,json
seeds=json.loads(Path('tree-seeds.json').read_text())['seeds']
def work(pair):
 i,seed=pair
 r=subprocess.run(['./mutate',str(44560+i)],input=' '.join(map(str,seed['heights'])),text=True,capture_output=True,check=True)
 return {'name':'walk-'+str(i+1),'heights':list(map(int,r.stdout.split())),'start':seed['name'],'walk':r.stderr.strip()}
with ThreadPoolExecutor(3) as ex: rows=list(ex.map(work,enumerate(seeds)))
Path('mutations.json').write_text(json.dumps({'seeds':rows},indent=2)+'\n')
for row in rows:print(row['name'],row['walk'])
