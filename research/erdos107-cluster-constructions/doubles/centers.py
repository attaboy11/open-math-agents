"""Generate the archived seventeen-center inputs from public convex-seven-free seeds."""
import argparse
from pathlib import Path
from random import Random
import json


def make(seed):
    ys=seed['heights']
    nr=int(seed['name'].split('-')[1])
    policies={
        'even-plus-one': sorted([2*i for i in range(16)]+[2*((nr-1)%16)+1]),
        'sample': sorted(Random(107000+nr).sample(range(32),17)),
    }
    return [dict(name=seed['name']+'-'+name, source=seed['name'],
                 source_labels=labels, points=[[i,ys[i]] for i in labels])
            for name,labels in policies.items()]


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('archives',type=Path,nargs='+')
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    all_seeds=[s for f in a.archives for s in json.loads(f.read_text())['seeds']]
    a.out.write_text(json.dumps([r for s in all_seeds for r in make(s)],indent=1)+'\n')
