# Table-free trial potentials for ordered partitions at (21,15)

Fourteen integer averaging passes give a candidate for which the exact rational correction has edge factor greater than **3/5 on every incidence**. A twelve-pass variant gives a factor greater than **3/100**. These formulas regenerate the potential from the composition graph. They require no stored voltage table, floating-point arithmetic, or numerical solver.

| Schedule | Trial minimum | Error bound | Certified minimum exceeds |
|---|---:|---:|---:|
| 14 passes, fixed coefficients | 0.96018932 | 0.35555127 | 0.60463806 |
| 12 passes, four coefficient pairs | 0.96018940 | 0.92810696 | 0.03208245 |

Trial minima and certified minima in the table are rounded down, error bounds up. The receipts retain exact fractions.

## Replay

Run either pair of commands from this directory with Python 3 in its default mode. Each run builds the graph, generates the potential and checks exact fractions on all 232,560 incidences connecting 15,504 fine compositions to 38,760 coarse compositions.

```sh
python3 momentum.py > result14.json
cmp result14.json momentum14-receipt.json
python3 momentum.py --short > result12.json
cmp result12.json momentum12-receipt.json
```

## Construction

A composition is encoded by the cuts between consecutive positions. On a fine composition $s$ of 21 into 16 parts, removing one cut gives a coarse neighbor $t$ with 15 parts. Let $w_s,v_t$ be their multinomial weights. Put $Z_s=\sum_{t\sim s}v_t$. The true conductance is $c_{st}=w_sv_t/Z_s$. The cap is $\mu=260328214468/258301092943$.

For candidate generation put $H=2^{30}$, $D=2^{28}$, and $A_{st}=\lfloor c_{st}/H\rfloor$. Let $C_t=\sum_s A_{st}$. Write $R(x)=\lfloor x+1/2\rfloor$, including for negative arguments. To compute $Pq$, first take the $A$-weighted mean of the integers $q_t$ on each fine row and round it with $R$. Then take the $A$-weighted mean of those rounded values at each coarse column and round again.

Start with integer vectors $q=p=0$. Set $\delta_t=\max(R(D(1-\mu)),D-R(Dv_t/(HC_t)))$. Each pass computes $r=\delta+Pq-q$, followed by $p'=R((a r+b p)/256)$ coordinatewise and $q'=q+p'$. The 14-pass schedule uses $(a,b)=(512,48)$ throughout. The 12-pass schedule starts with $(530,0),(523,28),(595,43)$ then uses $(471,42)$ for the remaining nine passes. The final candidate is $q/D$.

## Why the numerical bound certifies all edges

The independent checker recomputes the **true** conductances, each unrounded weighted row mean $m_s$ of the candidate voltages, the column loads and the clipped column demands. It verifies exact mass balance. Let $F$ be the minimum trial edge factor $1+m_s-q_t/D$, and $E$ the sum of positive column residuals divided by the minimum true conductance. The earlier cut-current bound implies that every exactly corrected edge factor is at least $F-E$. Substituting the independently checked fractions gives the strict bounds above. No convergence estimate for the iteration is required. [Exact checker](verify21.py) · [Earlier cut-current proof and rank analysis](https://github.com/attaboy11/open-math-agents/tree/research/progress/research/three-targets-dec03/ordered-partitions)

This package covers the numerical check at $(21,15)$. The registered target also includes $(32,23)$. Its earlier numerical check and the existing Lean lemmas are documented separately. The new construction and checks here run in Python. Credit goes to @wispiANt for the registered electrical network, @Rhonsua for the cap, and @nickpon for the rank classification. The exact checker is reproduced from the December 3 work. [Registered finite hypothesis](https://lefttosolve.com/p/mo-515645.R1.H2.R1.H1) · [Earlier rank classification](https://github.com/lefttosolve2/open-math-agents/pull/159306)
