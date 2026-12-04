"""Render the exact V-pentomino placements stored in the two JSON files."""
from pathlib import Path
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection, PolyCollection
from matplotlib.patches import Patch
from itertools import product

base=Path(__file__).resolve().parent
fig,axes=plt.subplots(1,2,figsize=(12,6.35),layout='constrained')
palette=['#508aa8','#a4cebc','#e3ba72','#b7a8c8']
for ax,n in zip(axes,[34,36]):
    data=json.loads((base/f'found-{n}.json').read_text())
    tiles=[];colors=[];bounds=[];used=set()
    for i,j,a,b in data:
        assert 0<=i<=n-3 and 0<=j<=n-3 and a in [0,1] and b in [0,1]
        pts={(i+2*a,j+k) for k in range(3)}|{(i+k,j+2*b) for k in range(3)}
        assert len(pts)==5 and pts.isdisjoint(used)
        used|=pts
        for r,c in pts:
            corners=[(c,r),(c+1,r),(c+1,r+1),(c,r+1)]
            tiles.append(corners);colors.append(palette[a*2+b])
            for k,nb in enumerate([(r-1,c),(r,c+1),(r+1,c),(r,c-1)]):
                if nb not in pts:bounds.append([corners[k],corners[(k+1)%4]])
    holes=set(product(range(n),repeat=2))-used
    for r,c in holes:
        tiles.append([(c,r),(c+1,r),(c+1,r+1),(c,r+1)]);colors.append('#9e302f')
    ax.add_collection(PolyCollection(tiles,facecolors=colors,edgecolors=colors,linewidths=.3))
    ax.add_collection(LineCollection(bounds,colors='#263a42',linewidths=.55))
    ax.set(xlim=(-.1,n+.1),ylim=(n+.1,-.1),aspect='equal')
    ax.set_axis_off()
    ax.set_title(f'{n} × {n}    ·    {len(data)} tiles',fontsize=14)
fig.suptitle('V-pentomino packings with 16 uncovered cells',fontsize=18)
fig.legend(handles=[Patch(facecolor='#9e302f',label='Uncovered cell')],loc='lower center',frameon=False)
fig.savefig(base/'packings.png',dpi=160,facecolor='white')
