"""Draw the unique polygon from the published integer heights."""
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter, MaxNLocator

directory = Path(__file__).resolve().parent
heights = [int(y) for y in (directory / "heights.txt").read_text().split()]
labels = [0, 2, 3, 4, 5, 6, 7]
x = list(range(33))
v = [y - 1100 * i + 36500 for i, y in enumerate(heights)]
color = "#006d77"
fig, (whole, detail) = plt.subplots(1, 2, figsize=(9.2, 3.8), width_ratios=[1.45, 1])
for ax in (whole, detail):
    ax.spines[["top", "right"]].set_visible(False)
    ax.spines[["bottom", "left"]].set_color("#92a0aa")
    ax.grid(axis="y", color="#e4e9ea", linewidth=.7)
    ax.set_axisbelow(True)
    ax.tick_params(colors="#46525c", length=3, labelsize=8)
    ax.set_xlabel("Point label", fontsize=9)
whole.scatter(x, v, s=21, color="#58636d", zorder=2)
closed = labels + labels[:1]
whole.fill([x[i] for i in closed], [v[i] for i in closed], color=color, alpha=.13)
whole.plot([x[i] for i in closed], [v[i] for i in closed], lw=1.3, color=color)
whole.scatter(labels, [v[i] for i in labels], s=27, color=color, zorder=3)
whole.annotate("0", (0,v[0]), xytext=(6,-3), textcoords="offset points", fontsize=9)
whole.set(title="All 33 points", ylabel="Transformed height", ylim=(-1200,39700))
whole.yaxis.set_major_formatter(FuncFormatter(lambda val, pos: f"{val:,.0f}"))
chain=labels[1:]
detail.plot(chain,[v[i] for i in chain],lw=1.8,marker="o",ms=5,color=color)
detail.plot([chain[0],chain[-1]],[v[chain[0]],v[chain[-1]]],ls="--",lw=1,color="#789198")
detail.set(title="Six vertices along the lower edge",xticks=chain,ylim=(3295,3303))
detail.yaxis.set_major_locator(MaxNLocator(integer=True, nbins=5))
fig.subplots_adjust(left=.09,right=.98,bottom=.25,top=.80,wspace=.30)
fig.text(.5,.95,"The only convex seven in the starting configuration",ha="center",va="top",fontsize=14,fontweight="bold")
fig.text(.5,.045,"The vertical shear y − 1100x + 36500 preserves convexity. The right panel enlarges the lower edge.",ha="center",fontsize=9,color="#46525c")
fig.savefig(directory / "seed.png",dpi=160,facecolor="white")
