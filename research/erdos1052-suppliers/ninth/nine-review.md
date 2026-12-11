# Independent review of the eight-supplier exclusion

11 December 2026 · Erdős 1052 H3 at e = 764 · Integer and rational arguments outside Lean

I reproduced the output of `nine.py` using the earlier `eight.py`, `supply764.py` and the [signed PacketLevels source](https://github.com/attaboy11/open-math-agents/blob/ba4e29c7f5c7280639225d7496a32cd7408fa26a/research/erdos1052-divisor-cost/order/PacketLevels.py). I checked the coverage argument and ran a second enumeration of the small sets and individual frontier tests.

## Coverage checks

The seven valuations outside the 41 packet sum to 760 through 762. Consequently some supplier exceeds 500 and contributes at least 100. This original reservation only provides an upper estimate. It need not be a separate supplier from those later assigned to a side. The global factor eps covers **all** large path gains, so allowing it on each side separately admits all possibilities.

For n ordinary suppliers and r large ones in D, the choice of search side needs the following distinctions.

* If r = 0, D has all suppliers specified. A is also safe when n = 6 because its only large supplier then exceeds the huge threshold.
* If r = 1, D has either one huge supplier or exactly one additional valuation to enumerate. When n = 5 the single large A supplier has valuation at least 353. When n = 6 the sole large supplier cannot lie in D.
* If r = 2 and n = 5, both these suppliers contribute at least 353 and no large one remains in A. If n = 4 then w+u ≥ 740. Either u ≥ 120 or w ≥ 502, so some side has only huge large suppliers. On the side with two such suppliers their individual lower bounds use the separate bound 382 on each.
* If r = 3 then n = 4 and A has no large supplier.

When removing huge suppliers, delete **all** their ancestors. An ancestor common to two paths may be counted twice for an upper bound. If an ancestor is itself a supplier, split the path immediately before it. Every deleted vertex belongs to at least one segment beginning with a deleted supplier and followed only by nonsuppliers. Their union has gain at most the product of the segment bounds, and no kept vertex depends on a removed child. This argument is independent of the smallest-child assignment used for the preliminary interval test.

In that preliminary test all terms are positive. Integer floors on lower endpoints and ceilings on upper endpoints enclose the exact products. The merged intervals are ordered with increasing right endpoints, so testing the last possible left endpoint cannot miss an intersection. For the grouped dyadic test, larger upper endpoints have proportionally larger lower endpoints. Rejection at the first still feasible upper endpoint using a bound on additional gain therefore rejects every later endpoint as well.

## Second enumeration

Run `python3 -B check9.py` beside `nine.py` with the same dependencies. [The second checker](check9.py) uses the earlier single-start bounds but visits small suppliers in decreasing H order. The product of the best remaining H values bounds all completions above, even before deducting consumed starts. It checks collisions at the end of a selection and obtains the same 816 sets as the original program.

The checker reuses the assignment and query generation of `nine.py`. It then searches each of the 5668 targets separately, without the dyadic levels, grouped endpoints or the control routine. Let G be the gain already collected, [l,h] the target interval, and f the processed vertices still available as children. A case with G>h is discarded. Any state with l≤G≤h would abort the check. For G<l, the smallest remaining prime z must satisfy

    1/(1−G/h) ≤ z+1 ≤ 2(|f|+2+I)/(1−G/l),

where I is one if an additional supplier is still permitted, zero otherwise. The next vertex contributes at least 1/(z+1) to the remaining inverse deficit. At most |f| minimal vertices have processed children. A possible new supplier without children adds at most one further path. The Mersenne starts have distinct powers of two as successors, so their total path deficit is at most 4/(z+1) by geometric summation. Following each minimal vertex through all its ancestors and allowing overlaps gives the upper inequality.

Within this interval the checker tries all available subsets with product d and successor 2ʲd, or 2ʲ3ʷd when the additional supplier of valuation w is still allowed. Selecting that supplier resets I to zero. Primality filters allow pseudoprimes and preserve every prime. The independent search [visits 1,484,701 nodes to maximum depth 33](check9.txt). No resource guard contributed an exclusion.

This confirms the eight-supplier exclusion, subject to the earlier premises, including the binary bound. The question at nine or more suppliers remains open.
