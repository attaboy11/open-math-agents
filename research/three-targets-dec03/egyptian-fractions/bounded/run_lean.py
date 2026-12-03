"""Run a single pinned Lean checker and record process status and resource use."""
import json,resource,subprocess,sys,time
from pathlib import Path
from shutil import which
t=time.monotonic()
command=sys.argv[1:] or ['lean','-j1','Bounded.lean']
with open('kernel.log','w') as f:
    result=subprocess.run(command,stdout=f,stderr=subprocess.STDOUT)
Path('kernel-time.json').write_text(json.dumps(dict(status=result.returncode,seconds=time.monotonic()-t,peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))+'\n')
sys.exit(result.returncode)
