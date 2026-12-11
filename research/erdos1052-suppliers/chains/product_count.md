# Polynomial growth forced by a rational product of prime chains

Independent argument for Erdős 1052 H3, 11 December 2026. This is a mathematical deduction outside Lean. It uses the limiting product and residue classes of the earlier Lean result `failure_narrow`. It improves the elementary Fibonacci-type restriction in the earlier two-chain notes when the product has an odd denominator greater than one. It does not prove that all rational products of disjoint prime chains are impossible.

## Scope and consequence

Suppose there are m ≥ 1 chains. On chain i the positive cumulative shifts are

    nᵢ,₁ < nᵢ,₂ < …,    nᵢ,ⱼ = tᵢ,₁ + … + tᵢ,ⱼ.

With starting prime pᵢ and recurrence P ↦ 2ᵗP−1 the limiting scaled prime is

    Xᵢ = pᵢ − ∑ⱼ 2^(−nᵢ,ⱼ).

Assume R = ∏ᵢ Xᵢ is a **non-dyadic rational**. This condition holds for a stable H3 support with finitely many leaves after cutting above every split and charge. In fact the processed abundance is 2^b 3^c divided by the product of all pending primes, by cancellation. On each remaining infinite chain starting with a pending prime pᵢ, the unprocessed abundance telescopes to pᵢ/Xᵢ. If W is the product of the pending primes having no future parent, then

    3^j / 2^h = 2^b 3^c / (W ∏ᵢ Xᵢ),
    R = 2^(h+b) / (3^(j−c) W).

The spare-charge condition gives c ≤ j−1. Every factor of W is an odd prime above three. The odd denominator of R thus contains 3, including when W is nontrivial.

Let Nᵢ(T) count the positive cumulative shifts of chain i at most T. Let C(T) count tuples with one positive cumulative shift from each chain and **sum** at most T. The sums are taken with multiplicity. Put σ=(−1)^m and fₖ={σ 2ᵏR}, where braces denote fractional part. These are eventually periodic and bounded away from zero.

* Without restrictions on the shifts, take δ to be the limiting mean of fₖ.
* If at least one chain has all sufficiently late shifts in a fixed odd class modulo 4, take δ to be the maximum of the four limiting means of fₖ over k in fixed classes modulo 4. This applies to the finite-leaf H3 setting.
* In the second case with R=2ᴷ/3ᵘ and u≥1, δ=(1+3⁻ᵘ)/2. The even powers of 2 modulo 3ᵘ run through the residues 1 modulo 3, the odd powers through those 2 modulo 3. Indeed v₃(4^(3ᵃ)−1)=a+1 by factoring a difference of cubes inductively. Squaring permutes the subgroup of odd order 3^(u−1). Multiplying by the sign or a power of 2 at most interchanges the two residue families. Their mean fractions are (1±3⁻ᵘ)/2.

Then

    liminf C(T)/T ≥ δ,      liminf ∏ᵢ Nᵢ(T)/T ≥ δ.

For the merged list E₁,E₂,… of all positive cumulative shifts, counting ties, this yields

    limsup Eₙ / nᵐ ≤ 1 / (δ mᵐ).

For example, with two chains and R=2ᴷ/3, the upper constant for Eₙ/n² is 3/8. If one chain has N₁(T)=O(T^α) with 0<α<1, the other must have N₂(T)=Ω(T^(1−α)). No balance of the two chains is asserted. The proof allows one count to grow linearly and the other very slowly.

## Counting lower-dimensional terms

For any subset J of chain indices write C_J(T) for the analogous sum count on J alone, using one zero-sum tuple for the empty set. All arguments below use integer T tending to infinity. For each nonempty J,

    C_J(T)−C_J(T−1) ≤ C_{J minus i}(T)   for every i in J.

Fixing the other entries leaves at most one way to obtain a given sum. For every proper subset I of J,

    C_I(T) = o(C_J(T)),   and   C_J(T+1)/C_J(T) → 1.

Here the subscript I denotes the subset count, not a chain number. To prove both statements, induct on the size of J, first treating subsets I obtained by deleting one chain. The empty-set count is constant at one for nonnegative arguments. For any fixed integer L, let B be the L-th positive cumulative shift on the deleted chain. Then C_J(T) ≥ L C_I(T−B), and by the induction hypothesis C_I(T−B)/C_I(T) → 1. Letting L grow proves the little-o claim. The increment bound now gives the ratio statement. Repeated deletion gives the other proper subsets.

Also, if a_J(s) is the number of tuples on J of sum exactly s, then

    ∑_{h≥1} 2^(−h) a_J(T+h) = o(C_J(T)).

For fixed h each normalized summand tends to zero by the ratio estimate. For large T the ratio of successive counts is at most 3/2, giving the summable majorant (3/4)^h. The empty-set version holds as well.

## The carry argument

Expand σR by multiplying the m absolutely convergent series. The full tuples occur with coefficient +1. Terms on each proper subset J have a fixed integer coefficient of absolute value ∏_{i outside J} pᵢ. Write b(s) for the resulting signed coefficient at total exponent s. For a cut k ≥ 0 the error

    Zₖ = ∑_{s>k} b(s) 2^(k−s)

has fractional part fₖ, since the omitted terms of 2ᵏσR are integers. For 0 ≤ k < T let Uₖ be the contribution of the full tuples alone, and let Vₖ bound all other terms by summing their absolute values. Then Uₖ ≥ 0 and

    |Zₖ−Uₖ| ≤ Vₖ,     ∑_{0≤k<T} Vₖ = o(C(T)).

Indeed a tuple of sum s ≤ T contributes weight at most one when summed over these cuts. If s>T its summed weight is below 2^(T−s). Apply the two counting estimates to each proper subset. The fixed coefficients are harmless.

Take D to be a positive denominator of R. Whenever Zₖ < 0 one has Vₖ ≥ 1/D because Zₖ is an integer multiple of 1/D. There are thus o(C(T)) such k. For every other k, Uₖ ≥ fₖ−Vₖ. Summing gives

    ∑_{0≤k<T} fₖ ≤ ∑_{0≤k<T} Uₖ + o(C(T)) ≤ C(T) + o(C(T)).

The second inequality follows from exactly the same weight estimates on the full tuples. This proves the lower bound with the overall mean.

For the sharper bound, the number of full tuples with sum ≤ T in any fixed class modulo 4 is C(T)/4+o(C(T)). Fix the other entries and vary an entry whose shifts are eventually in one fixed odd class. Its cumulative shifts cycle modulo 4, giving bounded discrepancy per choice of the other entries. The proper-subset estimate proves the assertion. For cuts k in a fixed class r modulo 4, a tuple of sum s ≤ T contributes at most

    ∑_{h≥1, h≡s−r mod 4} 2^(−h).

The sum of these four weights over the classes of s is one. Contributions of tuples with s>T are again negligible. Thus ∑_{0≤k<T, k≡r mod 4} Uₖ ≤ C(T)/4+o(C(T)). Applying the preceding lower estimate within each class separately proves the sharper assertion.

Finally C(T) ≤ ∏ᵢ Nᵢ(T) ≤ (∑ᵢ Nᵢ(T)/m)^m. At T=Eₙ−1 the total count is at most n−1. This proves the merged-exponent bound.

## An optional improvement along a subsequence

One also has

    liminf Eₙ / nᵐ ≤ Γ(1+1/m)^m / (δ mᵐ).

To see this, for s>0 let Gᵢ(s)=∑ⱼ exp(−s nᵢ,ⱼ). By integration of the nonnegative series, ∏ᵢGᵢ(s)=s∫₀^∞ C(t)exp(−st)dt, so liminf as s tends to zero of s∏ᵢGᵢ(s) is at least δ. If Eₙ ≥ L nᵐ eventually for some L>0, summing over the merged list and comparing with an integral gives

    ∑ᵢ Gᵢ(s) ≤ O(1) + Γ(1+1/m)(Ls)^(−1/m).

Combining with the arithmetic-geometric mean inequality gives L ≤ Γ(1+1/m)^m/(δ mᵐ). For two chains this bound is π/(16δ).
