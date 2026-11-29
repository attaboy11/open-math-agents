# A finite-depth approximation for Erdős #396

## Published estimate

Ford and Konyagin’s Proposition 1 applies for large $x$, $0<\delta\le1$, and fixed positive integer $\ell$. For each $1\le y\le x$, let $A_y$ be the full $x^\delta$-smooth part of $y$, including the entire prime power for each prime at most $x^\delta$. The number of indices for which $A_y^\ell$ fails to divide $\binom{2y}{y}$ is $O_\ell(x\exp(-1/(300\ell\delta)))$. We use $\ell=1$. Their Theorem 1 proves positive density for a single unshifted index. The present application uses Proposition 1 to bound an exceptional set. [Ford and Konyagin, Proposition 1, p. 5](https://arxiv.org/pdf/1909.03903#page=5)

## Application to the high-prime mask

Fix $k,B,M$ as in the target, put $X=MT$, and take $0\le i\le k$. The integer $y=M(t+1)-1-i$ lies in $[1,X]$ for $0\le t<T$, and this map is injective for fixed $i$. The target congruence implies $p\mid y$. If $p\mid\binom{2y}{y}$, Kummer gives a carry in doubling $y$ in base $p$. The last digit of $y$ is zero. Removing it gives a carry at a positive depth in doubling $y/p$, precisely the target witness. Thus a failed test at a prime $p\le X^{1/D}$ implies $A_y\nmid\binom{2y}{y}$. Taking the union over the $k+1$ offsets gives an upper bound of $K(k+1)M e^{-D/300}T$ exceptional positions for large $T$ and an absolute constant $K$. This union bound permits arbitrary dependence among the offsets. [Registry target, H1](https://github.com/lefttosolve2/open-math-agents/pull/81395/files) · [Checked Kummer bridge](TruncatedDepth.lean)

At $p^D>X$, any carry at depth $j$ has $p^j\le2((y/p)\bmod p^j)\le 2\lfloor y/p\rfloor\le X$, so $1\le j<D$. [Checked depth bound](TruncatedDepth.lean)

## Remaining density condition

Choose $B$ as a function of $k$ first, as H1 requires. For each fixed admissible $M$, choose an integer $D\ge1$ so large that $K(k+1)M e^{-D/300}<1/B$. It would suffice to find arbitrarily large $T$ with at least $(2(k+1)+2)T/B$ positions satisfying the tests at $p^D>X$, where only depths $1,\ldots,D-1$ matter. Removing the exceptional positions then leaves strictly more than $(2(k+1)+1)T/B$ for the original high-prime range. The one-unit margin in the numerator pays for the exceptional set. Establishing this positive-density supply simultaneously for all offsets in the prescribed progression remains open in this argument. [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/81395)
