# Small primes forced by a typical ternary cost

[Transfer calculation](README.md) · [Integer source](transfer.cpp) · [Prime packet in Lean](../DivisorCost.lean#L4398)

This strengthens the four-leaf counting argument to a restriction on a **finite prefix**. The total numbers of leaves, branches and charged vertices can all be unbounded. The proof below is mathematical, using the checked integer inequalities for the two transfer operators. It has not been formalized in Lean.

## Statement

Let W be a finite or infinite set of distinct prime numbers above three. Every prime above three dividing a successor p+1, p in W, must itself belong to W and occur with multiplicity one in the entire collection of successors. Define the abundance F as the product of (p+1)/p, in order of increasing p. Assume that 1 < F < 2.

Fix any ε with 0 < ε ≤ 1. There exist positive constants b, c, η depending only on ε such that, apart from at most O(X^(1−η)) positive integers j ≤ X, the following holds. There is a power of two B between jᵇ and j^ε for which **every** W as above with either of the following abundances satisfies the conclusion below.

* F = 3ʲ/2ʰ for some integer h.
* F = 3ʲ / (2ʰ(1+2⁻ʳ)) for some integers h,r with 2ʳ ≥ j^ε.

The second form includes the finite packets cut out by [Forest.shift_exists](../DivisorCost.lean#L4398) under the displayed size condition on r. In that application r is a prime divisor of a. A charge at p means 3 divides p+1. For p below B, call p pending if no q in W below B has p dividing q+1.

**Conclusion.** At least c log j distinct primes below B are charged, or the product of the pending primes below B exceeds B⁴. The latter alternative needs at least five pending primes. These words describe a cut in the forest. They imply neither five Mersenne leaves nor five infinite chains.

The result counts exceptional values of the packet cost j. It does not bound the density of feasible e or a. The constants can be very small and are not presented as numerical cutoffs.

## Proof

First set B = 2ᴺ and fix a nonnegative integer m. Count prefixes with at most m charged vertices and pending product at most B⁴. A child of p divides p+1 and is at most (p+1)/2, so every child of a prefix vertex is in the prefix. With one vertex for each p and an edge to each of its children, this is a finite forest. Pending vertices are its component roots.

At each vertex record the exponents t ≥ 1 and s ≥ 0 of two and three in its successor. Let K and L be their respective totals. Cancellation in the prefix product gives

    2ᴷ 3ᴸ = (prefix abundance) · (pending product) < 2 B⁴.

Consequently K+L ≤ 4N+1. In particular the number of prefix vertices is at most 4N+1.

### Counting the exceptional labels

Each uncharged leaf equals 2ᵗ−1. Its exponent is prime, distinct from those of the other uncharged leaves, and at most N. There are at most π(N) such leaves. We use only the classical estimate π(N) = o(N). Thus the number of leaves is at most m+π(N). In a finite forest the total excess of the numbers of children above one is the leaf count minus the number of components. So there are at most m+π(N) branching vertices.

Mark the charged vertices and their parents, all leaves and branching vertices, and each of the seven sieve primes 5 through 23 and its parent if present. The number of marks is at most

    4m + 2π(N) + 14.

Every unmarked run is unary, with uncharged children. Its positive shifts are odd and its prime residues avoid the sieve primes. Apply the [path estimate](README.md#1-counting-the-labels-on-one-clean-path) with x = 841/1000. The total x-weight of all possible words on a run, over every length and all starting residues, is bounded by an absolute constant. A marked vertex also has bounded total weight by summing x^(t+s) over t ≥ 1 and s ≥ 0.

Suppress the unmarked runs and order the remaining trees and siblings by their underlying prime values. For k marks there are at most exponentially many ordered shapes in k+1, including a possible run above each tree. Each component contains a marked leaf. The labels and shape determine the entire prefix recursively, even if the initial primes vary. It follows that the number of prefixes in the count is at most

    C^(m+π(N)+1) x^(−4N−1)

for an absolute C>1. It is essential that the positions of marks are recorded by intervening words. Selecting arbitrary positions independently would lose a factor growing with N for each charge.

### The unseen tail with no bound on its number of leaves

A vertex in the tail with no tail child either attaches to at least one pending prefix prime or is a true leaf. The first kind uses distinct pending primes, so there are at most 4N+1 of them. Each contributes at most 2/B to the inverse-product deficit, counting its assigned ancestors. Indeed, assign every tail vertex to one minimal tail descendant. Vertices assigned to a given minimal vertex z are a subset of its unique chain of ancestors. At height i the prime is at least 1+2ⁱ(z−1). The product of all their abundance factors is at most (z+1)/(z−1) by telescoping, hence the deficit is at most 2/(z+1).

For a true leaf z the successor is 2ᵗ3ˢ. In a shell 2ᵏ < z+1 ≤ 2^(k+1) there are at most k+2 choices since s ≤ k+1 and each s permits at most one t. Hence the sum of the deficits from these chains is bounded above by

    ∑_{k≥N} 2(k+2) 2^(−k) = O((N+1)2⁻ᴺ).

The deficit of a product of factors in [0,1] is at most the sum of the individual deficits. Apply this first to finite subproducts and pass to the limit. Thus the tail changes log₂ F by O((N+1)2⁻ᴺ), independently of all unseen labels. If 2ʳ ≥ B, the second permitted abundance differs on the logarithmic scale by at most an additional O(2⁻ᴺ). Each prefix therefore covers a single circular interval of length O((N+1)2⁻ᴺ) for the fractional part of j log₂ 3.

### Choosing the cutoff

Discard j < √X, at cost O(√X). Let q be the last continued fraction denominator of log₂ 3 at most X^(ε/2), and put N = floor(log₂ q). The [fixed-logarithm bound and spacing argument](README.md#3-counting-exponents) give q ≥ X^β for some β>0 depending only on ε, and separation at least 1/(2q) within each block of q consecutive j. For large X we have

    j^(β/2) ≤ 2ᴺ ≤ X^(ε/2) ≤ j^ε.

This cutoff is common to all the retained j in this range. Each covering interval can contain only O(N+1) points in a block of q indices. With d = 4 log₂(1000/841) < 1, the count of exceptions on the retained range is at most

    O(X (N+1) C^(m+π(N)+1) q^(d−1)).

Take m = floor(c log X) with c log C < β(1−d)/3. The factor (N+1) C^(π(N)+1) is X^o(1). The claimed power saving follows, for example with η = min(1/2, β(1−d)/3). Finally, choosing X along powers of two and summing the geometric bounds gives the same estimate for the set of j failing the stated existence conclusion.

The remaining obstacle is to control actual supports that can pay for many small charges or maintain a large pending product. The estimate treats neither of those possibilities as impossible.

## Application to actual prime packets

In the finite application with source 1+2ʳ, j factors of three and k binary factors, h = r−k. The size hypothesis here is automatic for 0 < ε ≤ 1. Indeed

    3ʲ ≤ 2ᵏ3ʲ = F(1+2ʳ) < 2(1+2ʳ).

For j ≥ 2 we have 2(1+j) ≤ 3ʲ by induction, so 2ʳ > j ≥ j^ε. For j=1 the inequality is immediate. The prime-support conditions follow from the packet equation. Since the right side contains each prime above three at most once, such a prime dividing any successor must belong to the support and cannot divide two successors.

If the pending-product alternative holds, the finite prefix has at least five roots. Every finite rooted component has a leaf and children are already included in the prefix. Thus there are at least five genuine leaves below B. If exactly m of all the prefix vertices are charged, at least max(5−m,0) of those leaves are Mersenne primes. In particular, for a fixed upper bound m ≤ 4 on the small charges, the first alternative becomes impossible for large j, and the lower bound 5−m applies outside the exceptional set.

This inference gives a lower bound on leaves in the few-charge regime. The registered H3 asks for an upper bound at every fixed e. The two tasks have different quantifiers.
