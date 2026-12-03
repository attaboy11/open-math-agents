"""Make independent four-block assemblies. Each 16-point child consists of a 6- and a 10-point block."""
from pathlib import Path
from random import Random
from recursive import shapes, draw, merge
import json
rng=Random(671431)
rows=[]
for j in range(24):
    top=rng.choice([c for c in shapes(32)[6,6] if c[0]==16])
    _,ls,rs,up=top; heights=[]; sizes=[];copies=[]
    for profile in (ls,rs):
        k,l,r,upper=rng.choice([v for v in shapes(16)[profile] if v[0] in (6,10)])
        components=[]
        for m,sig in [(k,l),(16-k,r)]:
            # Independent vertical scales and shears within each component.
            y=draw(m,sig,rng);scale=rng.randrange(1,7);tilt=rng.randrange(-7,8)
            components.append([scale*v+i*tilt for i,v in enumerate(y)])
        heights.append(merge(*components,upper));sizes.extend((k,16-k));copies.extend(components)
    H=merge(*heights,up)
    rows.append(dict(name=f'four-{j+1}',sizes=sizes,heights=H))
Path('assemblies.json').write_text(json.dumps(rows,indent=2)+'\n')
with open('assemblies.txt','w') as f:
    for a in rows: print(a['name'],*a['sizes'],*a['heights'],file=f)
