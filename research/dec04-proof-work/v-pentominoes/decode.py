"""Read shared cell edges in Zaman's two published OEIS drawings."""
from PIL import Image
from itertools import groupby, product
from collections import Counter
from pathlib import Path
import numpy as np
import json

def decode(n):
    rgb=np.asarray(Image.open(f'{n}.png'))[:,:,:3]
    mask=(rgb==[37,51,67]).all(axis=2)
    def grid(axis):
        selected=np.flatnonzero(mask.sum(axis=axis)>300)
        groups=groupby(enumerate(selected),lambda t:t[1]-t[0])
        return [int(np.mean([i for _,i in g])) for _,g in groups]
    x=grid(0);y=grid(1)
    assert len(x)==len(y)==n+1
    colors={(188,224,209),(185,215,237),(242,219,164),(217,198,229),(237,199,178)}
    cells=set()
    for i,j in product(range(n),repeat=2):
        piece=rgb[(y[i]+y[i+1])//2-4:(y[i]+y[i+1])//2+4,(x[j]+x[j+1])//2-4:(x[j]+x[j+1])//2+4,:]
        c=tuple(Counter(map(tuple,piece.reshape(-1,3))).most_common(1)[0][0])
        if c in colors:cells.add((i,j))
    def neighbors(i,j):
        mx=(x[j]+x[j+1])//2;my=(y[i]+y[i+1])//2
        for a,b,wall in [(i,j-1,mask[my,x[j]]),(i,j+1,mask[my,x[j+1]]),(i-1,j,mask[y[i],mx]),(i+1,j,mask[y[i+1],mx])]:
            if not wall and (a,b) in cells:yield (a,b)
    tiles=[]
    while cells:
        group={next(iter(cells))};stack=list(group)
        while stack:
            for s in neighbors(*stack.pop()):
                if s not in group:group.add(s);stack.append(s)
        cells-=group;i=min(r for r,c in group);j=min(c for r,c in group)
        valid=[(i,j,a,b) for a,b in product(range(2),repeat=2) if {(i+2*a,j+k) for k in range(3)}|{(i+k,j+2*b) for k in range(3)}==group]
        assert len(valid)==1,(group,i,j)
        tiles.extend(valid)
    return sorted(tiles)
if __name__=='__main__':
 for n in (27,31):
    t=decode(n)
    print(n,len(t),n*n-5*len(t))
    Path(f'zaman-{n}.json').write_text(json.dumps(t)+'\n')
