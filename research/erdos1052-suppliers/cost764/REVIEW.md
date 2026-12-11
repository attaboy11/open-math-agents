# Independent checks of the e = 764 result

11 December 2026 · Erdős 1052 H3 · Integer and rational computations outside Lean

I replayed the supplier calculation against the earlier PacketLevels script. The bounds for the 41 packet use its exact gain 48/41. The smallest-child convention is needed when bounding nonsupplier paths. It ensures every odd prime in the remaining multiplier exceeds the selected child. The shifts on distinct paths can compete for available primes. Ignoring this competition for an upper bound is safe.

For six or fewer suppliers, the valuation sum forces a reserved supplier with valuation at least 152. The coarse bound using 140 therefore has slack. If there are fewer than four ordinary suppliers, the product of the three largest gain bounds still dominates their contribution. If even one of the four is large the extra factor C(100) suffices for that supplier. The size and valuation tests leave the three listed ordinary sets. In the affine test, the strict inequality b<A follows by composing maps with slope at least two. Thus a reserved prime of valuation at least 753 must lie on the binary side. The split test permits every Mersenne path on both sides, widening the interval in the safe direction.

## Second calculation for D

[This script](next764.py) rechecks the exclusions at costs 0 through 3 without the dyadic packet search. Run `python3 next764.py` with assertions enabled. The [four rows](next764.txt) give cost, recursive call count and maximum depth.

Write F=A/D for the required abundance in the D packet. The chosen A=2ᵏ3ᶜ is the unique candidate giving 1<F<2. In increasing prime order let f be the set of exposed primes with no processed parent, L the remaining ternary cost, b the accumulated binary exponent and P the product of f. Cancellation gives the remaining inverse-abundance deficit

    δ = 1 − D·2ᵇ·3^(c−L)/(AP).

The verifier requires δ>0 at every reached state. Equality would be an unresolved complete candidate and immediately fail the check.

If z is the least unprocessed prime then

    1/δ ≤ z+1 ≤ 2(|f|+L+2)/δ.

The first comparison uses the contribution from z alone. For the second, partition the remaining vertices into paths, drawing an edge to each parent from one of its still-unprocessed children whenever there is one. Distinct parents cannot use the same child. Each path beginning at x has inverse deficit at most 2/(x+1) by telescoping the estimate at 1+2ⁱ(x−1). At most |f| paths can begin with a vertex having processed children and no unprocessed children. At most L further paths can start at charged leaves. Every other starting vertex has successor a power of two, with distinct exponents. Their total deficit is at most 4/(z+1) by geometric summation. The deficit of a product is at most the sum of its deficits, proving the interval.

Within that interval the program tries every z+1 = 2ʲ3ˢ times a subset product from f, with j≥1 and 0≤s≤L. The last processed vertex is always the largest member of f, so strict increase is enforced. Fermat tests cannot remove a prime. The search visits 1, 8, 528 and 3151 states and reaches no equality. The output therefore supports c≥5 after the separate cost-four comparison. The six-supplier exclusion and this cost bound both leave the unrestricted case open.
