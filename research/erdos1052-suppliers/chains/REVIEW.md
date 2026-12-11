# Independent review of the prime-ray restrictions

11 December 2026 · Erdős 1052 H3 · Mathematical and integer checks outside Lean

The claims in `product_count.md` and the original 13,360-shift and mean-shift bounds in `ray_bounds.md` survive this review. The conclusions below require the stated hypotheses, especially that the chains in the product comprise the entire remaining infinite support.

## Product of chains

After a finite cut above every charge, leaf and split, there are only finitely many pending primes. Each has at most one parent. Every vertex after the cut has one child, so it lies on a path from a pending prime. Any paths stopping after finitely many additional steps can be absorbed into the prefix. Thus the finite-leaf case permits the full cancellation argument. In the notation of the paper the denominator of the scaled product is divisible by three even if some prefix primes are permanently unmatched. Two chosen chains alone need not satisfy this if another infinite chain remains.

The proper-subset estimates allow arbitrarily different growth rates. For any fixed L the first L choices on a deleted chain permit at least L copies of the smaller count with argument decreased by a fixed amount. The induction on dimension gives asymptotic ratio one under that shift. The increment at each step is bounded by the smaller count, completing the induction. For the weighted tail, a ratio at most 3/2 eventually gives an absolute geometric majorant after division by the current count.

Multiplication by the sign makes all full-dimensional coefficients nonnegative. The entire contribution in absolute value of lower dimensions over all cuts is of smaller order than the full count. A negative signed tail costs at least the reciprocal of the fixed denominator in that error budget. At each other cut the full tail plus error dominates the fractional part. Summing separately in each residue class is valid because the cumulative shifts in any one eventually fixed odd class cycle through all four classes, giving an error bounded by a constant times a lower-dimensional count. The fractional-part means for denominator 3ᵘ follow from the order of 4 modulo 3ᵘ and its odd order subgroup. Ties in the merged list only decrease the number of entries strictly below the nth. The Laplace-transform and arithmetic-geometric-mean argument gives the stated bound along a subsequence.

## Modular check

I replayed the supplied Python script and separately built both adjacency lists on the units modulo 323323. Updating only neighbors of removed vertices reproduced 116 rounds, 39 survivors, four pure 7 cycles and one rotation of 7,3,3. Modulo 8191 the first returns to zero from phases 0,1,2 of this last word take 4711, 6733 and 13129 transitions, going to phases 1,2,0. The three lengths sum to 3·8191. Thus every phase and residue is visited and the longest nonzero stretch consists of 13128 vertices, hence 13127 shifts. In the constant 7 case the corresponding length is 126 vertices. Both ends of the modular walk can lose 116 vertices, so the 13360-shift obstruction follows. The potential modulo seven gives the stated telescoping identity and positive slack in each sufficiently late block of 13132 shifts.

These are necessary conditions. Neither computation excludes arbitrary rational products or rules out an infinite supply of Mersenne primes.
