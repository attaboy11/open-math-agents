# A sparsity estimate for small forests

[Exact integer check](transfer.cpp) · [Output](log.txt) · [Lean hypotheses](../DivisorCost.lean#L4686)

This is a mathematical argument using a finite computation. The argument and the C++ check are outside Lean. It extends the [fixed-pair observation](../chains/pairs.md) to variable primes, arbitrary finite initial segments and up to four leaves. No priority claim is made.

## Result

Write j for the positive integer in the limiting abundance 3ʲ/2ʰ of the prime packet. In the notation of the chain searches, j = J+1. A leaf has no child, including when its successor has a factor of three. Call a vertex charged if 3 divides its successor. We count charged vertices once regardless of the multiplicity of three.

There exist absolute constants c, η > 0 such that among j ≤ X at most O(X^(1−η)) integers j admit **any** of the following forests.

* The vertices are an infinite set W of distinct primes above three. Every prime factor above three of a successor q+1 belongs to W. It occurs with multiplicity one across the entire collection of successors.
* The product of (q+1)/q over W is 3ʲ/2ʰ strictly between 1 and 2 for some integer h.
* There are at most four leaves and at most c log j charged vertices.

In particular, this holds for the indicated subclass of DyadicCore. The estimate is uniform in the starting primes, the number of finite components, the positions of the charges, and the parameter e. It concerns **j**, not the density of possible values of e or a. Five leaves and unrestricted growth of the charge count are outside the conclusion. Neither the estimate nor its proof excludes an individual j.

## 1. Counting the labels on one clean path

At a vertex q, write q+1 = 2ᵗ 3ˢ times the product of its children. Then t ≥ 1, s ≥ 0. A path of consecutive uncharged unary vertices, each having an uncharged child, satisfies

    next = 2ᵗ current − 1.

Both primes are 1 modulo 3, so t is odd. Treat 5, 7, 11, 13, 17, 19 and 23 as special vertices, along with their parents if present. Outside them, the states modulo 5 obey the following transitions. The [Lean lemma](../DivisorCost.lean#L5216) gives the key cases.

| Current residue | t ≡ 1 mod 4 | t ≡ 3 mod 4 |
|---|---|---|
| 1 | 1 | 2 |
| 2 | 3 | impossible |
| 3 | impossible | 3 |
| 4 | 2 | 1 |

Thus every such path consists of at most two blocks with fixed t modulo 4 and at most three other transitions. The nonempty blocks can have residues 1 then 3. Empty blocks and earlier stops are permitted.

Put x = 841/1000, and M = 7·11·13·17·19·23 = 7,436,429. For c₀ = 1 or 3, consider the positive operator on functions on the units modulo M, extended by zero off the units,

    (A v)(p) = ∑_{t>0, t≡c₀ mod 4} xᵗ v(2ᵗp−1).

A block of k transitions has total word weight at most (Aᵏ 1)(p) from residue p. Each transition contributes xᵗ. The operator allows composites coprime to M, enlarging the count. The computation establishes

    c₀ = 1     ‖A⁶¹ 1‖∞ ≤ 972755114/1000000000
    c₀ = 3     ‖A⁴ 1‖∞  ≤ 800232545/1000000000.

Both are strictly below one. For a positive operator this is a strict contraction in the supremum norm for the indicated power. Group the powers into blocks of length 61 or 4. Geometric summation shows that all admissible words of arbitrary finite length in the given class have finite total weight. Taking a union over all starting residues costs a fixed factor at most M. Each of the at most three other transitions contributes at most ∑_{t≥1} xᵗ. We have therefore bounded the total weight of possible clean words, including the empty word, by an absolute constant independent of the starting prime.

To replay on a machine with a C++17 compiler, run

    g++ -O3 -std=c++17 transfer.cpp -o transfer
    ./transfer

The code uses no real-number arithmetic. Write (A v)(p) = x^c₀ G(p). Grouping by the first term gives

    G(p) = v(2^c₀ p−1) + x⁴ G(16p).

The map p ↦ 16p permutes the units. The initial tail bound 3 max v is valid because x⁴ < 3/5. Start 48 steps beyond each cycle endpoint with this bound, then work backwards to the endpoint and once around the cycle. This covers every omitted term. The code rounds every multiplication up, using x⁴ ≤ 500247/1000000. All iterates are upper bounds in units of 10⁻⁹. The multiplication guard keeps each numerator below 2⁶⁴. The 4,561,920 states cover every unit. The certificate concerns the two operator norms only.

## 2. From paths to a uniform covering

Cut W below 2ᴺ. Children are strictly smaller than their parents, so the prefix is a finite forest with at most four leaves. Its frontier, the vertices having no parent in this prefix, has at most four members. Let t and s be the labels just defined, and let K and L sum them over the prefix. Cancelling child primes in the prefix abundance shows

    2ᴷ 3ᴸ = (prefix abundance) · ∏(frontier primes) < 2 · 2^(4N).

In particular K+L ≤ 4N+1. If W has at most m charged vertices, mark every charged vertex, its parent if present, every special vertex and its parent, and all leaves and all vertices having two or more children. There are at most 2m+21 marked vertices, since the total excess at splits is at most three in a nonempty prefix. The empty prefix needs no marks.

Suppressing unmarked unary runs leaves an ordered forest of O(m+1) marked vertices. Order the children and the component roots by prime size. The number of ordered shapes is at most exponential in m+1, for example by the opening and closing parentheses encoding after adjoining an extra root. Include a possible unary run above each component's highest marked vertex. This gives only O(m+1) run slots. Each run has bounded total word weight by Section 1. Each marked vertex has bounded total label weight ∑_{t≥1,s≥0} x^(t+s). Given the shape and all labels, every actual prime is recovered from its children by subtracting one from the successor. There is no extra choice of starting primes. Thus for an absolute constant C>1 the number of possible prefixes is at most

    C^(m+1) x^(−4N−1).

Each tail splits into at most four chains for the purpose of bounding the product. Its minimal vertices are new leaves or attach to distinct prefix frontier vertices. The frontier count is at most the number of leaves already seen. Assign each tail vertex to one minimal descendant. The assigned vertices lie on that descendant's unique ancestor path. Telescoping, as in the [chain estimate](../chains/pairs.md), bounds their inverse-product deficit by 2/(1+q) for the minimal vertex q. This is at most 2·2^(−N). The total deficit is at most 8·2^(−N). For sufficiently large N, the logarithm to base two of the full abundance therefore lies in an interval of length O(2^(−N)) determined by the prefix. Reducing modulo one gives a circular interval of that length.

## 3. Counting exponents

Let α = log₂ 3, and let q be the last denominator of a simple continued fraction convergent to α with q ≤ X. Write q' for the next denominator. Two standard consequences of the best-approximation property are

    ‖dα‖ ≥ 1/(2q) for 0 < d < q,        ‖qα‖ < 1/q'.

The first follows from the preceding convergent with denominator q₋ and its error greater than 1/(q+q₋). Here ‖·‖ denotes distance to the nearest integer. For all large X, q ≥ X^b for some absolute b>0. Indeed the fixed-number case of Baker and Wüstholz, *Logarithmic forms and group varieties* (1993), bounds the nonzero form q log 3 − k log 2 from below in absolute value by q^(−A) for some absolute A and all large q with k nearest to qα. Both logarithms are of positive rationals and multiplicative independence is immediate. Since q' > X, the second continued fraction inequality gives the asserted bound after decreasing b if needed.

Take N = floor(log₂ q). In each block of q consecutive j, the points jα modulo one are separated by at least 1/(2q). Since the log abundance modulo one equals jα modulo one, each covering interval from Section 2 can contain only O(1) such points per block. Set d = 4 log₂(1000/841). The exact inequality 2·841⁴ > 1000⁴ gives d<1. For any common bound m on charged vertices the number of admissible j ≤ X is therefore at most

    O(X C^(m+1) q^(d−1)).

Choose c>0 so small that c log C < b(1−d)/2. For m ≤ c log X this proves the stated power saving with η = b(1−d)/2. For a fixed charge count, the weaker conclusion of density zero already follows from q tending to infinity, without the lower bound for logarithmic forms.
