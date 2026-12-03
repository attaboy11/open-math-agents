"""Split the bounded N=13 probe by the second left weight."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from bound import encode
from sys import argv
from pathlib import Path
d=Path(argv[1]); vs,_=encode(13,33)
for pair,limit in [('11',2),('20',3)]:
    base=(d/f'probe13-{pair}.cnf').read_text().splitlines()
    for k in range(limit+1):
        out=[f'p cnf {len(vs)} {len(base)-1+4}',*base[1:]]
        for t in range(1,5):
            v=vs[('x',1,t)]
            out.append(f'{v if k>=t else -v} 0')
        (d/f'sub13-{pair}-{k}.cnf').write_text('\n'.join(out)+'\n')
