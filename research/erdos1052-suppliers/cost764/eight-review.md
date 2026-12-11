# Independent review of the seven-supplier exclusion

11 December 2026 · Erdős 1052 H3 at e = 764 · Outside Lean

I replayed the binary verifier and its small cases, then reproduced the full output of `eight.py`. The local PacketLevels source has Git blob ID `9965f58242ac62f9f9840ea2a2c442fe41783aba`, matching the [signed archive](https://github.com/attaboy11/open-math-agents/blob/ba4e29c7f5c7280639225d7496a32cd7408fa26a/research/erdos1052-divisor-cost/order/PacketLevels.py).

## Coverage

The supplier whose valuation is at least 120 lies above the cutoff. The other five positions can be bounded in increasing order using the decreasing C(p), whether filled by ordinary or large suppliers. If one small supplier consumes another, the consumed member cannot also start a path continuing to a nonsupplier. The program accounts for this in its upper bounds. Assigning an upper factor for unspecified primes on both sides separately can only enlarge the admissible intervals.

If five ordinary suppliers occur, the sixth supplier outside the 41 packet has valuation above 382, so it must be on the binary side. With four ordinary suppliers, the two remaining large suppliers may both belong to D. In that case the binary search interval still includes the true residual gain. If precisely one large supplier belongs to each packet, the binary one has valuation at least 354. Deleting it and **all its ancestors** removes a single path. Its gain is bounded by C at the starting prime, since all later vertices are larger and uncharged. At a merger the other children remain in the search. No remaining prime can depend on a deleted child, and the known starts all survive. If neither large supplier belongs to D, D is searched with its exact gain and known suppliers.

The nine placements of 31 and 127 cover absence and both possible sides, including Mersenne primes already required by descendants of a supplier. The closure step admits repeat visits to vertices but rejects repeated consumption of a child. A forbidden child, a collision across packets or a second use of a child excludes a genuine solution. The tests may leave additional configurations in play. In particular a bound on the unknown side need not be tight.

## A second verification of the 2451 frontier tests

Run `python3 -B check8.py` alongside `eight.py`, with the same dependencies and assertions enabled. [This checker](check8.py) reuses the selection of test cases and gain formulas. It replaces the dyadic frontier check by an ordered recursion with exact integer cutoffs. The result is [564520 calls to maximum depth 32](check8.txt). I obtained the same counts with the weaker lower bound a ≥ 64 used in this checker and the original a ≥ 1433. This comparison only concerns the e = 764 calculation.

Let G be the gain from the forced closure and later choices, with final target interval [l,h]. A branch with G>h fails. A visit with l≤G≤h would require further investigation and aborts this certificate. For G<l let f be the currently unconsumed processed vertices. The least remaining prime z must satisfy

    1/(1−G/h) ≤ z+1 ≤ 2(|f|+2)/(1−G/l).

The actual residual deficit lies between 1−G/l and 1−G/h. The first new vertex alone contributes at least 1/(z+1). Every minimal new vertex has either a nonempty subset of f as children or a power of two as successor because all remaining vertices are uncharged. There are at most |f| of the former and the latter give a geometric series. Following the full ancestor path of each minimal vertex, allowing overlaps for an upper bound, yields at most 2(|f|+2)/(z+1) in total.

The recursion tries every power of two times a frontier subset product in this interval. A cutoff on z uses only the last **newly added** prime, since some forced primes can be much larger. A candidate passing the filters consumes its selected children and enters the frontier. The search guard raises an error and was never used to reject a state. The result excludes exactly seven suppliers. Combined with the previous six-supplier exclusion it requires at least eight, leaving existence unresolved.
