# How close the route is to the true minimum

The clockwise one-peg transfer constructed in the [signed proof](https://github.com/attaboy11/open-math-agents/commit/b9d7543f2d8a34885d1dd92b30013e411169d82d) takes fewer than 0.0027% more moves than the minimum for every positive number of disks. For every size from 1 through 24 its length equals the minimum. At size zero both lengths are zero.

## The lower bound

Let A(n) be the minimum and F(n) the constructed route length. Write T(X)(n) = X(n−2) + 2X(n−3) + 2X(n−4). In the four-peg directed cycle Bousch's Corollary 5.6 gives A(n) ≥ T(A)(n) for n ≥ 4. This applies to the transfer of a complete tower to its clockwise neighbor. [Bousch, Corollary 5.6](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/rot_thc.pdf)

The conjectured sequence satisfies F(n) = T(F)(n) + 32 for n ≥ 11, by its defining recurrence and initial values. Since the coefficients of T add to five, G(n) = F(n) + 8 satisfies G(n) = T(G)(n). All coefficients are positive, so any fixed multiple of A that dominates G on four consecutive anchor sizes at or after size 7 continues to dominate G forever. [Checked arithmetic and induction](LowerTarget.lean)

## Four finite anchors

| Disks | Exact minimum to next peg | Constructed route |
| ---: | ---: | ---: |
| 21 | 299,797 | 299,797 |
| 22 | 508,338 | 508,338 |
| 23 | 861,971 | 861,971 |
| 24 | 1,461,580 | 1,461,580 |

The 21-disk term also appears in the published OEIS b-file. We computed the larger minima by an exact shortest-path recurrence over every configuration through which the largest disk can move. Independent forward-row and backward-column implementations agree, including a byte-for-byte comparison of the vectors of 8,388,608 mixed endpoints used for the 24-disk adjacent minimum. Both use the same move rule and compressed lower-layer matrix construction. The computation uses no conjectured recurrence. [Methods and replay](exact-distances/README.md) · [Reference table](https://oeis.org/A338024/b338024.txt)

Set M = 299,797, the smallest of the four anchor values. On each anchor M(F(n)+8) ≤ (M+8)A(n), since A(n) = F(n) ≥ M. Apply the positive-coefficient recurrence to extend this inequality to every n ≥ 21. It follows that F(n) ≤ (1+8/M)A(n)−8. Thus the relative excess is at most 800/299797 percent, approximately 0.00266847%. Smaller sizes have exact minima. Proving that F(n) always equals A(n) is still open. Improving the constant +0 in Bousch's lower estimate to +32 for n ≥ 11 would suffice for equality with the checked initial data.

Lean checked the construction and the general arithmetic implication. The application of Bousch's published theorem and the large finite shortest-path computations are external inputs to the quantitative result.
