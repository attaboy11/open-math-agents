# Square-plus-factorial representations of factorial inputs

For every integer $m\ge4$, the equation $m!=x^2+i!$ with $x\ge0$ and $i\ge1$ has exactly one solution, $(x,i)=(0,m)$. The input values $1,2,6$ have respectively one, two and two representations under the same convention. This determines the sequence A358074 on all factorial inputs. Robert Israel's conjecture permits arbitrary input integers and remains open. Walter Robinson introduced the sequence and ceejcake registered the statement. [OEIS A358074](https://oeis.org/A358074) · [Registry](https://lefttosolve.com/p/oeis-a358074)

The argument uses the prime-divisibility method in §6 of Erdős and Obláth (1937). We use explicit prime bounds of Rosser and Schoenfeld and of Dusart to give a numerical cutoff, then verify the finite remainder by integer arithmetic. [Erdős–Obláth](https://renyi.hu/~p_erdos/1937-09.pdf) · [Rosser–Schoenfeld, Corollary 3, inequality (3.8)](https://doi.org/10.1215/ijm/1255631807) · [Statement and reference for Dusart’s interval theorem](https://rgmia.org/papers/v7n3/interval.pdf)

## A necessary divisibility condition

For $2\le i<m$, write $Q=m!/i!$. Then $m!-i!=i!(Q-1)>0$. Each prime $p$ in $(i/2,i]$ occurs exactly once in $i!$. For the difference to be a square its exponent of $p$ must be even, so $p\mid Q-1$. Hence the product $P$ of all primes in this interval divides $Q-1$. If $q$ is the least such prime, then $m<2q$. Otherwise $i<2q\le m$, giving $q\mid Q$ as well. [Lean proof of the divisibility step](PrimeObstruction.lean) · [Compiler and axiom audit](Lean-check.txt)

## All indices from 6,550 onward

Let $u=i/2\ge3275$. Dusart gives a prime in $(u,u(1+1/(2\log^2 u))]$. The upper endpoint is less than $2u$, so the least prime $q>u$ lies in our interval. It follows that $m-i<i/(2\log^2 u)$ and $m<4u$. Since $Q$ is a product of $m-i$ factors at most $m$, and $\log(4u)<2\log u$,
$$
\log Q\le(m-i)\log m<i/\log u<3i/10.
$$
Rosser and Schoenfeld give $\pi(2u)-\pi(u)>3u/(5\log u)$ for $u\ge20.5$. Every corresponding prime exceeds $u$. Thus $\log P>3u/5=3i/10$. This implies $0<Q-1<P$, contrary to $P\mid Q-1$. [Rosser–Schoenfeld](https://doi.org/10.1215/ijm/1255631807) · [Dusart bound](https://rgmia.org/papers/v7n3/interval.pdf)

## The remaining indices and endpoints

For each $2\le i<6550$, the script sieves the primes up to $i$, checks that the interval is nonempty and tests every $i<m<2q$. Of the 65,722 index pairs, only three satisfy $Q\equiv1\pmod P$.

| $i$ | $m$ | $m!-i!$ | Floor of the square root |
| ---: | ---: | ---: | ---: |
| 2 | 3 | 4 | 2 |
| 6 | 8 | 39,600 | 198 |
| 10 | 13 | 6,223,392,000 | 78,888 |

Only $3!-2!=2^2$ is square. With $i=1$, the difference is $3\bmod4$ for $m\ge4$. The two smaller differences are $2!-1!=1$ and $3!-1!=5$. For $i=m$, exactly the zero root works. For $i>m\ge1$, the difference is negative. These exhaust the registered possibilities. Running `python3 verify.py` requires only the Python standard library. The classification uses a written proof and an exhaustive finite computation. [Finite verifier](verify.py)
