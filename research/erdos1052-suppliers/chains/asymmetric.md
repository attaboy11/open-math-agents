# A bound on gaps on either single chain

This is a mathematical supplement to [the product count](product_count.md), outside Lean. The merged bound alone permits one chain to supply almost all the shifts. The argument here limits the next cumulative shift on each chain using the other chain. It combines the binary expansion of a rational approximation with the transfer estimate from the earlier Erdős 1052 divisor-cost work.

Let p, q be starting primes above 23, and take two infinite chains of primes as in the product count. Write nᵢ and mⱼ for their positive cumulative shifts. Within each chain assume the individual shifts are all 1 modulo 4 or all 3 modulo 4. The two chains may use different classes. Suppose

    X = p − ∑ 2^(−nᵢ),    Y = q − ∑ 2^(−mⱼ),    XY = 2ᴷ / D

with K a nonnegative integer and D a fixed positive odd integer. One may move the starting primes out any finite distance, increasing K by the sum of the two shifts. With d = log₂(1000/841) < 1/4 one has

    nᵢ₊₁ = o(2^(d nᵢ)),    mⱼ₊₁ = o(2^(d mⱼ)).

This applies to the actual two-chain case after a finite cut, including any unmatched prime factors in D. It gives no contradiction for linearly or quadratically growing sequences.

## Binary words on the second chain

The binary digits of z = q−Y are ones at positions mⱼ and zeros elsewhere. There are infinitely many zeros since otherwise every late shift is 1. In that case from a late prime Q the values would be 2ᵏ(Q−1)+1 for every k, giving a larger multiple of Q at k = Q−1. In particular z is strictly between zero and one.

Let W(b) be the number of distinct nonempty words of consecutive shifts on this chain with sum b. Include the empty word in W(0). The [earlier transfer estimate](https://github.com/attaboy11/open-math-agents/blob/ba4e29c7f5c7280639225d7496a32cd7408fa26a/research/erdos1052-divisor-cost/entropy/README.md) gives ∑ W(b) 2^(−db) < ∞. Indeed all primes here exceed the sieve primes, and we sum over the finitely many starting residues.

A length-r block of digits of z either is all zero or consists of some leading zeros, a first one, a word of shifts to the later ones, and trailing zeros. Thus the number H(r) of distinct blocks is at most

    1 + ∑_{0≤b<r} (r−b) W(b) = o(2^(d r)).

For the little-o bound divide by 2^(dr) and use that (r−b) 2^(−d(r−b)) is bounded and tends to zero for each fixed b. Sum against the convergent weight series. An alternative independent of the computational transfer bound uses any d with 2^(−d)/(1−2^(−4d)) < 1 by summing the geometric series of all shift words. For example d=1/2 works by that elementary argument.

## Approximating z from the other chain

Let Xᵢ = p − ∑_{k≤i} 2^(−nₖ) = Pᵢ/2^(nᵢ) with Pᵢ prime. Write B = D Pᵢ. The rational number

    zᵢ = q − 2^(K+nᵢ)/B

satisfies z < zᵢ < 1 for large i. Its numerator in this expression is odd, and it has exact denominator B since B is odd. Also

    0 < zᵢ − z = Y (Xᵢ−X)/Xᵢ < 2q · 2^(−nᵢ₊₁).

Put h=nᵢ₊₁−⌈log₂(4qB)⌉. If h is positive, the first h digits of z and zᵢ agree, since zᵢ has distance at least 1/(B·2ʰ) from every multiple of 2^(−h). Put r=⌈log₂ B⌉+1. Let L be the multiplicative order of 2 modulo B, so the digits of zᵢ are purely periodic with period L. The L cyclic length-r blocks of zᵢ are distinct. Indeed the corresponding L shifted fractions have distinct numerators modulo B, hence differ by at least 1/B > 2^(−r).

It follows that if h≥r then min(L,h−r+1) ≤ H(r). Also h < qL. To see the latter, the integer A=(2ᴸ−1) zᵢ is odd because the numerator and denominator of zᵢ are odd. Thus the last digit in its L-bit block is one. If h≥qL, then at every multiple jL for 1≤j≤q the prefix of z ends in a one. Each value

    Qⱼ = 2^(jL)q − floor(2^(jL)z)

is therefore a prime on the second chain, strictly above q. But Q₀=q and Qⱼ₊₁=2ᴸQⱼ−A through these q repetitions. This map permutes residues modulo q. Its orbit of zero returns to zero within q steps, a contradiction.

Hence h ≤ r + q H(r) in all cases. Since B is comparable to 2^(nᵢ) with constants depending only on D and p, this proves the first estimate. Interchanging the chains proves the second.
