# What local congruences forget about Mersenne leaves

12 December 2026 · [H3 of AaronChapman's reduction](https://github.com/lefttosolve2/open-math-agents/pull/219757) · [Earlier prime forests](../../erdos1052-divisor-cost/README.md)

At a fixed eligible even exponent e, H3 asks for one upper bound, independent of the odd exponent a, on the number of primes p in the support whose successor p+1 is a power of two. Such vertices are called Mersenne leaves. The examples here explain a limitation of one possible method. They give neither a solution nor a counterexample to H3.

## A prime example with a common binary source

In a tree, write every vertex as

    q = 2^t 3^s (product of its children) − 1.

Use the empty product 1 at a leaf. Its cost at two or three is the corresponding exponent t or s. The product of the gains (q+1)/q over a tree is 2^T 3^J divided by the root, where T and J are the total costs. All child factors cancel exactly.

Consider these two trees.

    X = 2^9 (2^17−1)(2^19−1) − 1
    Q = 2^13 · 7 · X − 1
    P = 2^61 − 1
    U = 4 · 3^73 · Q − 1
    V = 4 · 3^73 · P − 1

The labels of the first tree are U, Q, X, 7, 131071 and 524287. The second has V and P. All eight labels are distinct primes. The two trees have the same costs T=63 and J=73. The first has three Mersenne leaves, and the second has one. U and V agree modulo 2^15 · 3^74 · 5 · 13 · 37. They give different exact gains because the root denominators differ.

Both roots are 11 modulo 24. The quadratic character of two modulo each is negative. Thus for

    a = lcm((U−1)/2,(V−1)/2)

the integer a is odd and 2^a is −1 modulo both primes. Direct modular powering shows that both roots occur to exponent exactly one in this source. The other labels are seven modulo eight and do not divide this source. So even matching the two costs, these congruences and divisibility by the same source does not determine the leaf count in a partial tree.

**Why the example cannot occur in a full solution.** For U, the power of two with exponent (U−1)/7 is not one modulo U. Consequently 7 divides the order of two modulo U. Similarly 5 divides the order modulo V. For every odd b such that both roots divide 1+2^b, their orders divide 2b, hence 35 divides b. Now 11 divides 1+2^5, and 43 divides 1+2^7. Thus both primes must occur in the support. But 43+1 supplies 11 again, contradicting simplicity. This is the d=35 collision from the [earlier binary certificate](../../erdos1052-divisor-cost/binary/README.md). Here the order tests derive its applicability directly from the proposed branches.

The [verifier](liftcheck.py) uses the Lucas primality criterion for intermediate labels with certified factorizations of n−1. The two larger primes have a shorter check using n+1. For b=5 use the sequence V_i with V_0=2, V_1=b and V_i=bV_{i−1}−V_{i−2}. Modulo any prime r dividing n, write V_i=z^i+z^(−i) where z is a root of z²−bz+1 over the field of r² elements. The code computes these values by doubling. The checks

    V_(n+1) = 2 modulo n,
    gcd(V_((n+1)/3)−2,n) = 1

force the order of z to divide n+1 but not (n+1)/3, so 3^73 divides that order. The Frobenius map sends z to z or its inverse, so the order divides r−1 or r+1. Hence r≥3^73−1>√n, impossible for a composite n. [Full output](lift.txt).

There is a second, elementary [example](check.py) without the common-source requirement. The two roots are 2^61−1 and 2^31 · 1777 · 524287−1 with 1777=2·7·127−1. The roots agree modulo 2^31, total costs are (61,0) and the leaf counts are one and three. [Output](check.txt).

## Arbitrarily many formal leaves under any fixed congruence test

Here we relax primality to pairwise coprimality and the absence of small factors. We retain prime exponents at the Mersenne leaves. The construction concerns only tests of the indicated local form. It does not exclude methods that use the entire structure, exact prime orders or a modulus that grows with the tree.

Fix a modulus 2^k M with M odd and a trial division bound B. There are trees with arbitrarily many leaves such that all labels are pairwise coprime, odd, above B and free of prime factors ≤B. No label supplies three. With D the sum of all binary costs and R the root,

    R ≡ 2^D−1 modulo 2^k M,    R < 2^D−1.

The ratio 2^D/R can be made arbitrarily close to one. Thus the root residue and the exact binary total D can coincide with those of a single formal leaf at the same D. The comparison label 2^D−1 need not be prime, and D need not be prime.

Enlarge M by including three and every odd prime through B. Write L for the order of two modulo this enlarged M. Choose n≥2 arbitrarily large with n≡1 modulo L, and t≥max(1,k) with t≡1 modulo L. Multiply M by the odd integers

    2^s−1 and |2^t(1−2^s)−1|,     1 ≤ s ≤ n,

to get M′. Choose increasing prime exponents m_i>max(2,k) with p_i=2^(m_i)−1 above B, congruent to one modulo M′ and every earlier vertex. At each stage this is possible by choosing m_i congruent to one modulo the order of two modulo the product of the indicated odd moduli, using Dirichlet's theorem on primes in arithmetic progressions.

Set G_1=p_1, with this label counted once. For 2≤i<n form G_i=2G_(i−1)p_i−1. At the last merge put G_n=2^t G_(n−1)p_n−1. Every nonfinal label is one modulo M′. The final label is one modulo M. Thus all labels avoid the trial divisors and supply no factors of three.

For pairwise coprimality, fix any earlier label w introduced at stage j<n. Modulo w the value of G_j is zero if w=G_j, or minus one if w=p_j and j≥2. Subsequent ordinary merges send the residue z to 2z−1, giving 1−2^s after the appropriate number of steps. These noninitial residues are coprime to w by construction of M′. At the last merge the residue is −1 or 2^t(1−2^s)−1, again coprime. New leaves are one modulo earlier labels, and G_n is −1 modulo p_n.

Finally D=∑m_i+n−2+t is one modulo L. Thus R=G_n and 2^D−1 both equal one modulo M and minus one modulo 2^k. For the relative error, let D_i be the total through the ith stage and r_i=G_i/2^(D_i). Then

    r_1=1−2^(−m_1),
    r_i=r_(i−1)(1−2^(−m_i))−2^(−D_i).

In particular 0<1−r_n≤(2n−1)2^(−m_1), and the final subtraction and the positive earlier losses imply R<2^D−1. Choose m_1 large after n is fixed.

## Replay and scope

Run in this directory with standard-library Python 3.10 or newer, with assertions enabled.

    python3 -BI check.py > first.log
    diff check.txt first.log
    python3 -BI liftcheck.py > second.log
    diff lift.txt second.log

The two finite prime examples have integer verifiers. The general construction is a mathematical argument outside Lean. It does not construct infinitely many Mersenne primes. The next question is whether the requirements on the multiplicative orders coming from many different subtrees necessarily force a repeated prime in the full support. The forest vocabulary and collision rule follow the authors credited in the earlier work, including futurum-dev, VestigeClub and adammcarter.
