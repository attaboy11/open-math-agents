# An Erdős–Szekeres bound with one exceptional mixed triple

Let a planar point set have distinct horizontal coordinates and no three collinear. Fix a binary tree whose leaves are the points in increasing horizontal order. At each internal node choose a sign. At a positive node the expected turns of increasing triples with two points in its left child and one in its right child are positive, and the expected turns with one in its left child and two in its right child are negative. At a negative node reverse these expectations. Each triple is tested at the unique node where it first meets both children.

**Theorem.** If at most one triple disagrees with these expectations, then a set with no convex polygon of more than $m$ vertices has at most $2^{m-1}$ points, for every integer $m\ge3$.

Baek and Balko prove the bound for decomposable sets, permitting the horizontal orders to interleave. Here the leaves at every split must comprise consecutive intervals, and one orientation can disagree with the assigned tree. The proof below extends the consecutive-interval argument. The general Erdős–Szekeres conjecture has no such tree hypothesis. [Baek–Balko, §4, Theorem 8](https://doi.org/10.4230/LIPIcs.SoCG.2025.13) · [Journal version](https://doi.org/10.1016/j.jcta.2026.106195)

## The clean recurrence

A cup or cap is an increasing sequence in which every triple turns positively or negatively, respectively. Any pair is both. Write $a,b$ for upper bounds on the largest cup and cap, where $1\le a,b\le m$, and put $M=m-1$. Define

$$
P(a,b)=
\begin{cases}
\binom{a+b-2}{a-1},&a+b\le m+1,\\
\displaystyle\sum_{j=m-b}^{a-1}\binom{M}{j},&a+b\ge m+1 .
\end{cases}
$$

The formulas agree on the boundary and $P(a,b)=P(b,a)$. At a clean positive split $L,R$, put $c=\operatorname{cup}(L),d=\operatorname{cap}(R)$. Any one right point extends a left cup and any one left point extends a right cap. A left cup and a right cap together form a convex polygon: its lower chain consists of the left cup and the last right vertex, and its upper chain of the first left vertex and the right cap. Consequently $c<a,d<b,c+d\le m$, and the child bounds are $P(c,b)$ and $P(a,d)$. Clean negative splits exchange left with right in these cup and cap roles.

Here are the elementary bounds and equality conditions used below.

* If $a=1$ or $b=1$, any set with those bounds has at most one point, and $P(a,b)=1$. At an actual split both bounds are at least two. For $a+b\le m+1$, $P(t+1,b)-P(t,b)=\binom{t+b-2}{t}>0$ for $1\le t<a$, and the symmetric difference is also positive. This includes the step from $t=1$. Pascal's identity therefore gives $P(c,b)+P(a,d)\le P(a,b)$, with equality only at $c=a-1,d=b-1$ for $a,b\ge2$.
* Suppose $a+b\ge m+2$. Set $\ell=m-b,u=a-1$. The left child's bound is at most the binomial mass on $[\ell,\max(\ell,c-1)]$. When $c+b<m+1$, this follows strictly from $\binom{c+b-2}{b-1}<\binom{M}{b-1}$. The right bound is analogously at most the mass on $[\min(u,m-d),u]$, with strictness when $a+d<m+1$. The intervals are disjoint: $\ell<u$, $c-1<u$, $\ell<m-d$, and $c-1<m-d$. Thus equality requires both children to saturate their bounds, $c+b,a+d\ge m+1$, and $c+d=m$, so that the intervals touch.
* For $2\le a<m,\ b\ge3$, the difference $P(a,b)-P(a-1,b)$ is at least two. In the lower triangle it is $\binom{a+b-3}{a-1}$; above the diagonal it is $\binom{M}{a-1}$. For $b\ge3$ the specific difference $P(m-1,b)-P(m-2,b)=m-1$. For $a=m,\ b\ge3$, $P(m,b)-P(m-1,b)=1$.

Induction gives the clean-tree bound $P(a,b)$, which also applies to every subset of a clean tree by pruning absent leaves and contracting singleton branches. To prove the stated result it suffices to restore this bound at the node of the exception. Every ancestral split is clean and uses the same recurrence. Vertical reflection exchanges cup with cap and the two node signs. Reversal of horizontal order exchanges child roles and the two classes of mixed triples. Applying these symmetries reduces to a positive exceptional node with a single negatively oriented triple $x<y<z$, where $x,y\in L$ and $z\in R$. Here inequalities between point labels refer to horizontal order.

## An exceptional split with at least two points on the right

A right point other than $z$ shows $c<a$, and an arbitrary left point shows $d<b$. If a selected left cup and right cap omit any of $x,y,z$, their union remains convex. Thus $c+d\ge m+2$ is impossible: one can delete one offending vertex from a union of maximum chains to retain at least $m+1$ points. For $c+d\le m$ the clean recurrence applies.

It remains to consider $c+d=m+1$. Avoidance now requires that every maximum left cup contains $x,y$, and every maximum right cap contains $z$. Deleting $x$ on the left and $z$ on the right lowers those maxima, so
$$
|L|+|R|\le P(c-1,b)+P(a,d-1)+2
=P(a,b)-\binom M{c-1}+2\le P(a,b).
$$
In the equality calculation, both reduced child states lie on or above the diagonal: $d<b$ gives $c-1+b\ge m+1$, and $c<a$ similarly gives $a+d-1\ge m+1$. Their two binomial intervals omit exactly rank $c-1$. Since $2\le c,d\le m-1$, the missing binomial coefficient is at least $m-1\ge2$.

## The singleton right child

Now $R=\{z\}$. Write $D=L$. If $\operatorname{cup}(D)<a$, the ordinary recurrence with $d=1$ applies. Indeed $c+1\le m$ and $1<b$ since the exceptional triple is a cap. Otherwise $\operatorname{cup}(D)=a$. Every $a$-cup must contain $x,y$, or $z$ would extend it. Removing $x$ then gives $|D|+1\le P(a-1,b)+2$. The cap $x,y,z$ forces $b\ge3$. The difference estimate above proves the desired bound whenever $a<m$. For $a=m$, an overrun forces the clean old set to attain $|D|=P(m,b)$.

The geometry places the two exceptional old points precisely. They are adjacent in $D$, every point $k<x$ satisfies $kxy>0$, and every $k>y$ satisfies $xyk<0$, where signs denote orientations of the listed triples. To see this, for fixed rightmost $z$, positivity of $i,j,z$ with $i<j$ is equivalent to the strict ordering $(z_y-i_y)/(z_x-i_x)<(z_y-j_y)/(z_x-j_x)$. Reversing just the pair $x,y$ therefore forces adjacency. On four increasing points the four triple signs in lexicographic order have at most one change. Thus $kxy,kxz,kyz,xyz=(kxy,+,+,-)$ forces $kxy>0$. Similarly $xyk,xyz,xkz,ykz=(xyk,-,+,+)$ forces $xyk<0$. The four-point property follows by writing the two longer secant slopes as weighted averages of adjacent secant slopes. In particular, every $m$-cup of $D$ ends in $x,y$.

The clean bound $P(m-1,b)<P(m,b)=|D|$ guarantees an $m$-cup in $D$. Consider the top split $A,B$ of the extremal clean tree $D$. Each child attains its clean bound. The strict upper-triangle equality condition applies since $m+b\ge m+3$.

* At a positive split the pair must straddle the cut. If both lie in $A$, any later point from $B$ would give $xyk>0$. If both lie in $B$, an earlier point from $A$ would give $kxy<0$. An $m$-cup therefore crosses, and it consists of an $(m-1)$-cup of $A$ with a singleton of $B$. Appending any point of $B$ to any such cup gives an $m$-cup, so every $(m-1)$-cup of $A$ contains $x$. But $|A|=P(m-1,b)$, and removing $x$ lowers its cup bound. This contradicts $P(m-1,b)-P(m-2,b)=m-1\ge2$.
* At a negative split the pair cannot straddle the cut: adjacency would make $x$ the last point of $A$ and $y$ the first point of $B$. Any other earlier point in $A$ would give $kxy<0$; any later point in $B$ would give $xyk>0$. A two-point $D$ could not attain an $m$-cup. If both lie in $B$, choose any $m$-cup. It must cross, since appending any one point of $A$ on the left to an $m$-cup of $B$ would make a cup of length $m+1$. Thus $\operatorname{cup}(B)=m-1$, any such cup must contain the compulsory point $x$, and $|B|=P(m-1,b)$ yields the same contradiction after deletion.
* The remaining possibility is a negative split with $x,y\in A$. Put $d=\operatorname{cap}(A)$, $c=\operatorname{cup}(B)$. Then $d<b, c+d=m, |A|=P(m,d)$. If $d\ge3$, the set $A\cup\{z\}$ again exceeds the stated bound for capacities $m,d$. Its largest polygon is at most $m$ by inclusion. Every cap containing $z$ has length at most three since the only negative old-pair comparison with $z$ is $xyz$, so its cap bound remains $d$. The smaller instance has the identical singleton-exception form. Induction on $b$ closes this case.
* The possibility $d=1$ is excluded by $x,y\in A$. If $d=2$, take a $c$-cup $K$ in $B$, with $c=m-2$. The chain $x,K,z$ is a cup by the negative split and the positive comparisons with $z$. Its internal vertices lie strictly below the chord $xz$, while $y$ lies above that chord by $xyz<0$. The upper chain $x,y,z$ and lower chain $x,K,z$ therefore form a convex polygon with $c+3=m+1$ vertices. This is the last contradiction.

Taking $a=b=m$ gives $P(m,m)=2^{m-1}$. In particular a counterexample on 33 points to the convex-heptagon bound would have to disagree with every such consecutive binary tree on at least two triples.


## A five-point example in a fixed projection

In horizontal order, take the points $(0,0),(1,0),(2,1),(3,3),(4,1)$ and label them $0,1,2,3,4$. Their first four points form a cup and have a clean recursive tree obtained by separating the leftmost vertex at each step. At the final negative split separating vertex $4$ on the right, the sole erroneous orientation is $(0,1,4)$. For the four possible root cuts, the numbers of erroneous mixed triples for the positive and negative choices respectively are $(4,2),(2,7),(2,7),(5,1)$. Thus no clean consecutive tree exists for this horizontal ordering. The integer determinant checks and the independent minimization over all signed trees are in [example.py](example.py). This example makes no assertion about a change of projection or an interleaved decomposition.
