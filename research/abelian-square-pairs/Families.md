# Why the proposed exceptions really survive at every size

For [OEIS A268084](https://oeis.org/A268084), the disjoint pairs of billylubanski (notes #2416472 and #2416630) and the prefix path of LRC07 (#2416492) motivate the following smaller counting problem. The proposed families come from the ternary search in this project.

**Claim.** For every integer k ≥ 0, each of the listed patterns of 2k+1 pairs has exactly k types on the retained path. Thus a lower bound of k+1 on *all* retained paths would be false. The converse, that these families exhaust the paths with at most k types up to swapping letters, remains open. Extra squares in an actual binary word may use omitted vertices.

Write + for xx, − for yy and . for either xy or yx. The path height H is the running excess of x over y. Retain every pair boundary and the midpoint of every + or − pair. Omit the midpoint of each . pair. Count distinct pairs (h,d) obtained from retained vertices i, i+h, i+2h, where h > 0 and both height increments are d. The first half then has (h+d)/2 copies of x. Swapping the letters changes only the sign of d.

## A plateau between two equal runs

Let the pattern be +^a .^t +^a with 0 ≤ a ≤ k and t = 2k+1−2a. This includes the all-mixed case at a = 0. Measure positions from the center of the plateau and subtract its height. On retained vertices the height is

    F(i) = min(0,i+t) + max(0,i−t).

The plateau extends from −t to t, with only every second vertex retained. Its center 0 is omitted since t is odd.

Suppose a triple with endpoint positions l ≤ −t and r ≥ t has midpoint m. Its average endpoint height equals (l+r)/2 = m. The formula gives F(m) = m only for m = 0, which is impossible. A triple strictly crossing just one change of slope cannot have equal increments either. Indeed, one of the two halves uses just one slope and the other averages two distinct slopes, or the midpoint itself is the corner and the slopes differ.

Thus all triples lie on single straight pieces. A rising run of length 2a gives precisely (h,h) for 1 ≤ h ≤ a. Both runs give the same types. The plateau gives (2j,0) for 1 ≤ j ≤ floor(t/2). These two lists are disjoint and together have a+floor(t/2) = k members.

## Two copies of a rising and falling path

Let P = +^a −^b, where a,b ≥ 1 and a+b = k. Consider P . P. Set the central missing midpoint at position 0 and translate the heights so that the endpoints of the middle pair have height zero. At distance u outward from the left edge of that pair the height is f(u) = min(u,4b−u). At distance v outward from its right edge the height is g(v) = min(v,4a−v). Both distances range from 0 through 2k.

Suppose a triple has endpoints −1−u and 1+v. If u=v the midpoint is missing. By reflecting the graph and exchanging a and b if needed, assume u>v. The midpoint is integral, so s = (u−v−2)/2 is a nonnegative integer. Equal increments would require

    f(u) + g(v) = 2f(s).

If s > 2b then the right side is 8b−u+v+2, strictly larger than the left side, which is at most 4b−u+v. Otherwise the right side is u−v−2. There are three possibilities.

* If u ≤ 2b, the left side is at least u−v.
* If u > 2b and v ≤ 2a, equality requires u−v = 2b+1, contradicting parity.
* If u > 2b and v > 2a, equality requires u = 2k+1, outside the path.

Consequently every triple is entirely in one copy of P. A triple strictly crossing its turning point is impossible by the single-corner argument above. The only types are (h,h) for 1 ≤ h ≤ a and (h,−h) for 1 ≤ h ≤ b. Both copies give the same list of a+b = k distinct types.

## Verification scope

[FamilyGeometry.lean](FamilyGeometry.lean) verifies the integer-coordinate exclusions for all parameters. The lemmas are `plateau_cross`, `plateau_one_turn`, `double_tent_cross` and `tent_turn` in namespace `PairCount`. The translation from words to these formulas and the counts of types on straight segments are given here in prose. The formal geometry does not assume either proposed classification.
