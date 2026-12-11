# Small odd powers of three in the unitary perfect equation

Take a ≥ 1 and a finite set S of primes above three. The equation is

    (1+2ᵃ)(1+3ᵉ) ∏_{p∈S}(p+1) = 2^(a+1) 3ᵉ ∏_{p∈S}p.

The solutions for e=1 are exactly (a,S) = (1,∅), (2,{5}), (6,{5,7,13}), giving 6, 60, 87360. For e=3, 5 and 7 there are no solutions. There is no restriction on the number of suppliers. The e=1 and e=3 arguments are elementary. At e=5 and e=7 the proof includes integer computations. All proofs here are outside Lean and these exponents are outside AaronChapman’s H3.

Use the forest and chain estimates from the companion [small even exponent argument](../even/lowe.md), following futurum-dev, VestigeClub and adammcarter. A supplier is a prime p in S with 3 dividing p+1. Its cost is v₃(p+1). We also call suppliers charged vertices. A tip has no prime factor above three in its successor p+1. The vertices forced by the ternary source and their descendants can be cancelled. Write T for the remaining vertices and F for the product over T of g(p)=(p+1)/p. Their roots must divide 1+2ᵃ. Every non-root p has a unique parent q with p dividing q+1. The chain starting at p, going up toward a root, contributes at most B(p)=(p+1)/(p−1), by induction using q ≥ 2p−1. Products of upper bounds over several chains are valid even if they overlap, since g(p)>1.

## e = 1

No vertices are removed. We need F = (3/2)/(1+2⁻ᵃ) with ternary budget one including the binary source. At a=1,2 the source forces exactly ∅ and {5}, respectively. At a=3 the source 9 exceeds the budget. For a≥4 the uncharged tips (Mersenne primes) alone cannot suffice, since their chains contribute at most 384/275 < 24/17 by the even exponent argument. So a charged tip exists. The budget forces a even, and the charged root forced by 1+2ᵃ ≡ 2 modulo three must itself be that tip. This root is 1 modulo four by the order of 2, so its successor has exactly one factor of two. It is therefore 5.

Now a ≡ 2 modulo four. At a=6 the source 65 forces 5, 13 and then 7. At a=10 the source 1025 repeats 5. These closures from the sources are exhaustive, since the largest missing vertex would need a larger missing parent. Direct substitution checks all three listed solutions.

Suppose a≥14. Remove the isolated root 5. All remaining vertices are 1 modulo three and every tip is a Mersenne prime 2ᵐ−1. For odd m≥h with h odd and h≥3, all their chains together contribute at most

    1 / (1 − (4/3)·2^(1−h)).

Indeed their inverse bounds are 1−2^(1−m), and we may sum the losses over every odd exponent. We must reach (5/4)/(1+2⁻ᵃ), so 7 occurs since m≥5 alone gives at most 12/11.

Any parent q of p has q+1=tp with t ≡ 2 modulo six. If 7 does not have parent 13 then its parent, if any, is at least 139. The next two candidates are 55 (composite) and 97 (successor divisible by 7²). The chain from 31 contributes at most g(31)g(61)B(243), since 121 is composite and omitting 61 gives at most g(31)B(123), a smaller bound. The chain from 127 contributes at most 256/253, since 253 is composite. Even allowing these chains and the whole tail m≥9 gives only

    (8/7)(140/138)(32/31)(62/61)(244/242)(256/253)(192/191)
    = 167772160/134482909 < (5/4)/(1+2⁻¹⁴).

Thus 13 is the parent of 7. Removing these two gains leaves (65/64)/(1+2⁻ᵃ), too small to allow 31. Beyond 127 we may take h=13 since 9 is composite and 2¹¹−1=23·89. Any parent of 127 is at least 1015, since 2·127−1=253 is composite and the next allowed multiplier is eight. The first possible parent of 13 is 103. Apart from 103, all candidates with t<32 fail. Specifically 25 and 259 are composite, 181 would supply 7 a second time, and 337 would supply 13 twice. Without 103 we can reach only

    (416/414)(128/127)(1016/1014)(3072/3071)
    = 8388608/8264061 < (65/64)/(1+2⁻¹⁴).

Removing the forced gain of 103 leaves (515/512)/(1+2⁻ᵃ), too small to allow 127. Since 205 is composite the parent of 103, if present, is at least 823. This gives at most

    (824/822)(3072/3071) = 421888/420727 < (515/512)/(1+2⁻¹⁴).

That exhausts the possibilities.

## e = 3

Here 28=4·7 and 7+1=8. After cancelling 7 one obtains

    (1+2ᵃ) ∏_{p∈T}(p+1) = 2^(a−4) 3³ ∏_{p∈T}p,   7 ∉ T.

This is exactly the residual equation for e=4. The companion argument uses only the absence of 7, so excludes e=3 unchanged.

## e = 5 and 7

For e=5 the source 244=4·61 forces 61 and 31 by 62=2·31 and 32=2⁵. For e=7 the source 2188=4·547 forces 547, 137 and 23 by 548=4·137, 138=2·3·23, 24=8·3. These primes are verified by trial division. Each forced closure consumes eight powers of two, implying a≥7. In each case cancellation gives

    (1+2ᵃ) ∏_{p∈T}(p+1) = 2^(a−7) 3⁵ ∏_{p∈T}p,
    F = (243/128)/(1+2⁻ᵃ).

For a≤23 compute both source closures directly, as in [checklow.py](checklow.py). At 24≤a≤110 the [binary collision certificates](../even/README.md) already exclude every case. For a=111 the prime 25781083 divides 1+2¹¹¹. Its successor supplies the prime 920753 whose successor is divisible by 17². The short script checks the primalities, divisibilities and the three rational comparisons at e=1. For a≥112 we exclude the closed interval [(243/128)(1−2⁻¹¹²),243/128], enclosing the required F.

For odd a the binary source spends at least one factor of three, so the total cost in T is at most four. For even a designate one charged root r dividing 1+2ᵃ, which exists because this source is two modulo three. It is 1 modulo four. Temporarily discount one unit of its cost. The total cost after the discount is again at most four. In both cases the cancelled primes are forbidden.

The calculation modifies the [dyadic packet search](https://github.com/attaboy11/open-math-agents/tree/ba4e29c7f5c7280639225d7496a32cd7408fa26a/research/erdos1052-divisor-cost/order). Process primes below X=2ᵐ in order of dyadic layers. At each cut, f is the sorted set of unused processed vertices other than the designated root, c the discounted cost and k the number of factors of two in processed successors. A fourth state field r is 1 if no root has been designated yet, and otherwise stores its prime. The partial gain is exactly

    2^k · 3^(c+[r>1]) / (r ∏f).

A designated root cannot have a parent, so never goes into f. At a new prime p permit an ordinary choice, or designate it as the special root when eligible, or omit it. Leaving the designation unused covers odd a. The candidates satisfy p+1=2^j 3^s d for j≥1 and d a product of a subset of the old frontier. No new candidate has a child in the same layer since children are odd primes at most (p+1)/2≤X/2. Enumerate every compatible set of choices with disjoint children and c≤4. The Fermat tests to bases 2, 3, 5 and 7 are necessary for primality, so false positives only add choices.

For pruning, remove an unprocessed designated root from the unseen forest. Its own contribution to the inverse deficit 1−1/F_unseen is at most 1/X. The remaining unseen forest still has all its children available, since the removed vertex was a root. Its total cost is at most 4−c, so the original inverse deficit bound applies to it. This justifies the single extra upward-rounded term when r=1.

Here is the rest of the pruning argument. Assign each remaining unseen vertex to one minimal unseen descendant. For a chain starting at q with u=q+1, the inverse deficit is at most 2/u by the bound B. Deficits add as upper bounds under products. For a fixed odd part z of u, test dyadic multiples u>X up to a fixed horizon. At the first possible prime q, bound its singleton gain by deficit 1/u, then follow possible parents 2q−1 for up to three steps. A more distant parent starts at 4q−1 or later, so its full chain costs at most 1/(2q), already covered by the singleton at 2q−1. If 2q−1 is composite, allow 4q−1, or 8q−1 when q ≡ 1 modulo three and the cost is exhausted, because 4q−1 is then composite and 6q−1 spends a three. At any depth or horizon cutoff use the entire remaining chain bound. Every larger candidate of the same odd part has successor at least 2u and thus costs at most the first singleton.

The minimal vertices are uncharged tips, charged tips or parents of processed children. For uncharged tips use the geometric bound 4/u from the first possible Mersenne successor u. For charged tips allow up to 4−c copies of the worst single chain for odd parts 3ˢ with 1≤s≤4−c. For parents of processed children split the chain bound equally among the children. Each frontier vertex pays at most its maximum possible share, since it can only have one parent. For any group of j children with product d the bound per child is at most min(2/X,1/d)/j. This also allows pruning larger subsets by using the j smallest elements of f. All bounds are rounded upwards in units of 2⁻¹⁹².

If the partial gain P exceeds the upper endpoint discard it. Otherwise discard only if the unseen upper bound fails to reach 1−P/lo where lo is the lower endpoint. Rounding this requirement upwards to the same grid does not change that comparison. The verifier exits with an assertion failure if a depth or state limit prevents the calculation from finishing. An empty layer is required.

Two optimizations make the search faster. For v=v₂(a) between 1 and 4 choose r=2^(2ᵛ)+1, respectively 5, 17, 257 or 65537. These are prime by trial division, equal two modulo three, and divide 1+2ᵃ because a/2ᵛ is odd. For v≥5 any charged root r has v₂(ordᵣ(2))=v+1, since the order divides 2a and does not divide a. Thus r ≡ 1 modulo 64. By the supplementary law for 2, the number 2 is a quadratic residue modulo r, so the order divides (r−1)/2, giving r ≡ 1 modulo 128.

For a possible designated root still unseen at cut X, sharpen 1/X as follows. If any child is unseen, r+1≥6X since r+1 is divisible by six times that child. Otherwise r+1=2·3ˢd with d a subset product of f and 1≤s≤5−c. The power of two is exactly one since r ≡ 1 modulo four. Check all such successors between X and 6X with the preceding root and primality filters. Their smallest possible value, or 6X if none, gives a valid lower bound on r+1. Its reciprocal suffices for the inverse deficit of r alone.

## Replay

Run `python3 -I checklow.py` and `python3 -I speedodd.py` with assertions enabled. Both scripts use only the Python standard library. Compare the [small checks](checklow.txt) and [layer counts](speedodd.txt). The [dyadic verifier](speedodd.py) enables the optional discounted root with `even=True`, which also covers odd a because the designation can be omitted. The separate [binary closure check](../even/README.md) supplies the cases 24≤a≤110.

| e | Excluded vertices | Maximum surviving states in one layer | First empty layer |
|---|---|---|---|
| 5 | 31, 61 | 807 | 42 |
| 7 | 23, 137, 547 | 63,095 | 66 |

Both empty layers exclude every a≥112. This finishes the classification through e=7 when combined with the small binary checks and the companion even-exponent argument.
