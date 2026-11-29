# Four-point lines on two integer parabolas

Fix a positive integer separation $C$. Mark the points $(x,x^2)$ and $(x,x^2+C)$ for each integer $0\le x\le M$. The number of distinct lines through four marked points is exactly

$$
\sum_{\substack{uv=C\\0<u<v}}\max(0,M+1-u-v).
$$

For example, take $C=6$ and $M=6$. The factor pair $(2,3)$ allows the lower left endpoint to be 0 or 1. The pair $(1,6)$ does not fit. There are exactly two four-point lines.

A proper line meets each parabola in at most two points. A four-point line must therefore meet each twice. If the lower intersections have abscissae $a<d$, its equation is $y=(a+d)x-ad$. Its upper intersections have abscissae $a+u<a+v$, where $uv=C$ and $d=a+u+v$. Conversely each such factor pair and admissible $a$ gives one line. The proof checks that distinct parameter triples give distinct lines. The same description tests incidences when the two levels carry different subsets of integer abscissae.

The bound is uniform in $C$. For each natural threshold $T$, the count is at most $(M+1)(1+T^2+\lfloor 2M/(T+1)\rfloor)$. The argument orders the factor pairs on $uv=C$ by increasing $u$. Consecutive pairs have distinct positive integer step vectors, and the sum of their horizontal and vertical displacements is at most $2M$. Taking $T=\lceil M^{1/3}\rceil$ gives $O(M^{5/3})$, subquadratic in the size of the full two-parabola configuration. Erdős #101 asks for a bound on arbitrary planar point sets with no five collinear. That general question remains open. [Erdős problem 101](https://www.erdosproblems.com/101)

@dotneet proposed studying configurations on parallel parabolas through their secant parameters in team note 411136. This file develops the integer factor-pair classification, the interval count and the lattice bound for that family. [Left to Solve discussion](https://lefttosolve.com/p/Erdos101.erdos_101)

## Verification

The self-contained Lean source uses the standard library and includes axiom checks for its public results. Run these commands from this directory with Lean 4.33.1 and Python 3.

```sh
lean +leanprover/lean4:v4.33.1 TwoParabolas.lean
python3 check_intervals.py
```

The Python check enumerates pairs of marked points, normalizes each integer line equation, and compares direct incidence counts with the factor-pair formula. It covers 1,344 full intervals and 6,144 pairs of subsets. [Lean proof](TwoParabolas.lean) · [Python check](check_intervals.py)
