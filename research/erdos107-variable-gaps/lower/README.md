# How many fixed horizontal grids can realize all ordered point types?

A grid is a strictly increasing list of real horizontal coordinates. The heights may be chosen afresh on each grid. An ordered point type specifies the signs of all triangle determinants in that left-to-right labeling, with no three points collinear.

**Two grids are necessary for six labels. More generally, at least $2^{\lfloor(n-3)/3\rfloor}$ grids are necessary for $n\ge 3$.** For 33 labels the lower bound is 1,024. The statement concerns coverage of all ordered point types. The witnesses need not avoid convex heptagons.

## A six-point certificate

Let $a,b,c,d,e>0$ be the five consecutive horizontal gaps, and write $D_{ijk}$ for the signed twice-area of points $i,j,k$. Define

$$ H=ad(c+d+e)-be(a+b+c). $$

The polynomial identity

$$
 e(b+c)(a+b+c)D_{012}-a(b+c)(c+d+e)D_{034}
 +a(c+d)(a+b+c)D_{135}-a(b+c)(a+b+c)D_{245}
 +H D_{013}=0
$$

holds for arbitrary heights. It can be obtained from the alternating $4$-row minors of the five triangle-area forms after subtracting an affine function of $x$ from the heights to set the first two to zero. The identity itself is verified by polynomial expansion. If $D_{012},D_{034},D_{135},D_{245}$ have signs $-,+,-,+$, then the first four terms are strictly negative. Consequently $H$ has the sign of $D_{013}$. Reflecting all heights changes every area sign together and leaves $H$ unchanged. Thus for either alternating pattern the sign of $H$ is positive exactly when $D_{012}$ and $D_{013}$ have opposite signs.

These two integral templates have nonzero values on all twenty triples. Their first and last three points have equally spaced horizontal coordinates.

| Required sign of $H$ | Horizontal coordinates | Heights | $D_{012},D_{034},D_{135},D_{245},D_{013},D_{345}$ |
|---|---|---|---|
| Negative | $0,2,4,6,7,8$ | $-11,1,12,0,2,-1$ | $-2,1,-2,1,-50,-5$ |
| Positive | $0,1,2,3,5,7$ | $6,0,-7,1,-2,2$ | $-1,1,-2,2,13,14$ |

The wall values are $-4$ and $4$. Any realizing grid for either template must have the indicated sign, and therefore one grid cannot realize both.

## An independent choice every three new points

Fix a binary word of length $k$. Start with three equally spaced, noncollinear points at $(0,0),(1,0),(2,-1)$. For each successive bit choose the corresponding template and identify its first three points with the last three points already constructed. The result has $3+3k$ labels. Here is an explicit integral construction proving that every choice can be made, even if it reverses the orientation of an incoming template.

Let the old final three horizontal coordinates be $X_0,X_0+h,X_0+2h$ and their heights be $u,v,w$, with $h>0$ and $w-2v+u\ne0$. In the template denote the first three horizontal coordinates by $0,s,2s$ and the first three heights by $p,q,2q-p-1$. Set $\alpha=-(w-2v+u)$. First multiply both coordinates of every old point by $s>0$. Send each template point $(x,y)$ to

$$
 X'=sX_0+hx,\qquad
 Y'=su+s\alpha(y-p)+(v-u-\alpha(q-p))x .
$$

The first three images are the three scaled old points. The horizontal gaps are scaled by $h$, so the new points follow all old points, and the next final three have equal horizontal gaps. Triangle determinants of the incoming template are multiplied by $hs\alpha\ne0$. Thus its last triple remains noncollinear, and the induction hypotheses are restored. The factors in $H$ are horizontal differences, so $H$ is scaled by $h^3>0$ on the incoming window. The old windows also keep their prescribed signs. Their order types and those of the incoming window are allowed a simultaneous reflection within that window, which leaves the required wall sign intact.

The construction protects all local determinants in the chosen windows. To put the entire configuration in general position, set $B=X_{n-1}-X_0$ and $Q=1+B^3$, then replace every height $Y_i$ by $QY_i+X_i^2$. Every triangle's new determinant is

$$ QD_{ijk}+(X_j-X_i)(X_k-X_i)(X_k-X_j). $$

The second term is a positive integer less than $Q$. The sign of every nonzero integral determinant survives, and every zero becomes positive. For sizes $n$ between $3+3k$ and $5+3k$, append the remaining one or two points at successive larger integer horizontal coordinates with arbitrary integer heights before applying the same perturbation.

A grid determines a single sign for $H$ at each of the $k$ windows starting at labels $0,3,\ldots,3(k-1)$. A zero sign rules out both local templates at that window. Any realization of a type constructed above must reproduce its prescribed sequence of $k$ signs by the six-point certificate. Distinct words therefore require different grids, proving the lower bound. The argument continues to hold if types that differ by a simultaneous vertical reflection are identified, since the word is unchanged by that reflection.

## Verification

* [GridSeparation.lean](GridSeparation.lean) proves the universal signed-area identity, the strict sign implication, and incompatibility of two explicit six-point ordered point types on every grid. [Kernel audit](lean.log)
* [GridGluing.lean](GridGluing.lean) checks the two overlapping templates, the exact affine match of the three vertices, the area transformation, and the integer perturbation formula and inequalities. The induction and counting argument above are in prose. [Kernel audit](gluing.log)
* [check1024.py](check1024.py) constructs the 1,024 assignments for 33 labels with integer arithmetic. It verifies every local sign, all 5,586,944 triangle determinants, and distinctness of the full orientation signatures. The word-to-grid lower bound uses the universal polynomial identity. [Reproduction receipt](receipt-33.json)

The Lean sources use Mathlib with Lean 4.33.1. Compile GridSeparation first, then include its output directory in the Lean path before compiling GridGluing. Reproduce the full 33-point check with `python3 check1024.py --out receipt-33.json`.
