"""Draw the independently verified ES(7) specimen from compact.points, using Matplotlib."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from matplotlib.ticker import FuncFormatter

here = Path(__file__).resolve().parent
source = here / "compact.points"
points = [tuple(map(int, row.split())) for row in source.read_text().splitlines()]
audit = json.loads((here / "compact-audit.json").read_text())
assert sha256(source.read_bytes()).hexdigest() == audit["input_sha256"]
assert len(points) == 33 and audit["counts"][7] == 1 and audit["largest_convex_size"] == 7

def turn(i, j, k):
    (a,b),(c,d),(e,f) = (points[n] for n in (i,j,k))
    return (c-a)*(f-b) - (d-b)*(e-a)

def half_hull(order):
    stack = []
    for i in order:
        while len(stack) >= 2 and turn(stack[-2], stack[-1], i) <= 0:
            stack.pop()
        stack.append(i)
    return stack

assert all(turn(*t) != 0 for t in combinations(range(33),3))
ordered = sorted(audit["witness"], key=points.__getitem__)
hull = half_hull(ordered)[:-1] + half_hull(ordered[::-1])[:-1]
pivot = hull.index(10)
hull = hull[pivot:] + hull[:pivot]
assert hull == [10, 15, 14, 13, 32, 12, 11]
assert all(turn(hull[i-2], hull[i-1], hull[i]) > 0 for i in range(7))

ink, muted, grid = "#172c39", "#526773", "#dce4e5"
accent, edge, pale = "#b3411d", "#ab3a1c", "#fcdfd0"
bg = "#fffdfa"
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10.5,
                     "axes.unicode_minus":True, "savefig.facecolor":bg})
fig = plt.figure(figsize=(14.6,7.05), facecolor=bg)
gs = fig.add_gridspec(1,3,left=.073,right=.975,bottom=.259,top=.754,wspace=.33,
                      width_ratios=[1.14,1,1.06])
axs = [fig.add_subplot(gs[0,i]) for i in range(3)]
fig.text(.072,.925,"The only convex heptagon among 33 points",size=25,weight="bold",color=ink)
fig.text(.073,.865,"Of the 4,272,048 ways to choose seven points, exactly one puts all seven on their convex hull.",size=13,color=muted)

def display(ax, shear=0):
    def xy(i):
        x,y=points[i]
        return x,y+shear*x
    walk = [xy(i) for i in (hull + hull[:1])]
    ax.fill(*zip(*walk),color=pale,zorder=2.0)
    ax.plot(*zip(*walk),color=edge,lw=1.8,zorder=2.6,solid_joinstyle="round")
    other = [xy(i) for i in range(len(points)) if i not in hull]
    ax.scatter(*zip(*other),s=23,color=muted,linewidth=.6,edgecolor=bg,zorder=3,clip_on=True)
    ax.scatter(*zip(*[xy(i) for i in hull]),s=38,color=accent,linewidth=.9,
               edgecolor=bg,zorder=4,clip_on=True)
    ax.set_facecolor(bg)
    ax.grid(color=grid,lw=.65,zorder=0)
    ax.spines[["top","right"]].set_visible(False)
    for s in ["bottom","left"]:
        ax.spines[s].set_color("#9eafb3")
    ax.tick_params(axis="both",colors=muted,length=3,pad=4,labelsize=9)
    ax.set_xlabel("x",color=ink,labelpad=7,size=11,style="italic")
    return xy

def title(ax,t):
    ax.set_title(t,loc="left",size=13.5,weight="bold",color=ink,pad=13)

def label(ax,pos,num,offset,ha="center",va="center"):
    ax.annotate(str(num),pos,xytext=offset,textcoords="offset points",
                ha=ha,va=va,fontweight="bold",fontsize=11,color=edge,zorder=6,
                bbox=dict(facecolor=bg,edgecolor="none",pad=1.3,alpha=.92),
                arrowprops=dict(arrowstyle="-",lw=.7,color=edge,shrinkA=2,shrinkB=4))

overview,middle,detail=axs
display(overview)
overview.set(xlim=(-45,1005),ylim=(-59000,167000),xticks=[0,250,500,750,1000],
             yticks=[-50000,0,50000,100000,150000])
thousands=FuncFormatter(lambda n,_: "0" if n==0 else f"{n/1000:g}k".replace("-","−"))
overview.yaxis.set_major_formatter(thousands)
overview.set_ylabel("y",style="italic",color=ink,labelpad=3)
title(overview,"Full configuration")
# The indicated rectangle has precisely the middle panel's limits.
overview.add_patch(Rectangle((343,-51500),135,48500,fill=False,edgecolor=edge,
                             linestyle=(0,(2.5,2.5)),lw=1.05,zorder=4.5))
xy=display(middle)
middle.set(xlim=(343,478),ylim=(-51500,-3000),xticks=[350,380,410,440,470],
           yticks=[-50000,-40000,-30000,-20000,-10000])
middle.yaxis.set_major_formatter(thousands)
middle.set_ylabel("y",style="italic",color=ink,labelpad=3)
title(middle,"The seven vertices")
label(middle,xy(10),10,(-15,7))
label(middle,xy(11),11,(-13,-9))
uv=display(detail,shear=14)
detail.set(xlim=(360,479),ylim=(344,600),xticks=[370,400,430,460],
           yticks=[350,400,450,500,550,600])
detail.set_ylabel("y + 14x",style="italic",color=ink,labelpad=3)
title(detail,"The five upper vertices")
for i,ofs in {12:(-13,-9),32:(-3,16),13:(0,15),14:(13,6),15:(-15,-8)}.items():
    label(detail,uv(i),i,ofs)

fig.text(.073,.135,"Counterclockwise vertex order",weight="bold",size=11.5,color=ink)
fig.text(.289,.135,"10  →  15  →  14  →  13  →  32  →  12  →  11  →  10",size=11.5,color=accent,weight="bold")
fig.text(.073,.077,"All axes are linear with separate horizontal and vertical scales. The right panel uses the affine shear (x, y) ↦ (x, y + 14x), which preserves convexity.",color=muted,size=10)
fig.savefig(here/"one-heptagon.png",dpi=175)
