# A268084, pair boundaries and recoverable midpoints

This folder concerns [the mixed equality step](https://lefttosolve.com/p/oeis-a268084.R1.H2.R1.H2) of Sudharsan Rajendiran's OEIS A268084 and Jamie Simpson's conjecture. Credits for the project discussions go to billylubanski for the disjoint pairs method, Lean lemmas and prefix pruning in notes #2416472, #2416630 and #2416444, and LRC07 for the prefix-path approach in #2416492. The new experiment uses only those vertices of the prefix path fixed by a ternary pair pattern.

## The augmented path

Let a binary word have length 4k+3. Drop either endpoint and group the remaining letters into 2k+1 consecutive pairs. Write + for xx, − for yy and . for either xy or yx. Set H to the running excess of x over y in the original letters of the paired portion. H(0)=0. At each pair boundary H changes by twice the sign of that pair, taking . as zero. At its midpoint a signed pair adds its sign to the preceding height. The midpoint of a mixed pair is omitted entirely.

For three retained positions i, i+h, i+2h with h positive and H(i)+H(i+2h)=2H(i+h), count one type (h,H(i+h)−H(i)). Both halves have precisely (h+H(i+h)−H(i))/2 copies of x, so every type counts toward the registered number of nonequivalent squares. Other squares might depend on orientations or the dropped endpoint. This is a lower bound.

Conjecture for the augmented path, k positive. Normalize by swapping letters if needed to make the first nonzero sign positive. The only normalized patterns with at most k types are

* all mixed pairs,
* +^a .^(2k+1−2a) +^a with 1≤a≤k,
* P . P with P=+^a −^b, a,b positive and a+b=k.

All have k types in the tested range. This statement has no proof for unbounded k here.

### Why this suffices for the exact mixed step

The all-mixed pattern forces k balanced types by taking 2j pairs for j=1 through k. Any identical adjacent letters anywhere in the word then give an additional pure type, so equality forces alternation.

For P . P, the runs x^(2a) and y^(2b) give a+b=k distinct pure types. Any mixed square exceeds the budget. This also handles the second pattern when a=k, using x^(2k) alone.

For +^a .^t +^a with t≥3, the x-runs and the mixed pairs force a pure x-types and floor(t/2)=k−a balanced types. An adjacent yy would be an additional type. If there is no yy, the intervening mixed pairs must be (yx)^u (xy)^v, since xy cannot precede yx. One of u,v is at least two. At the corresponding end we find xxyxyx or its reverse, a mixed square of odd half-length three with two x and one y per half, giving a further type.

## Reproduce the finite search

Run the following from this directory. The C++ search prints one CSV row per completed k. The separate Python program directly loops over all normalized words through k=6.

```sh
g++ -O3 -Wall -Wextra -std=c++17 augmented.cpp -o augmented
./augmented 20
python3 augmented_direct.py
```

The C++ search appends one pair at a time, testing the possible new triples ending at each retained position. Every previously certified triple persists under extension, so a prefix already exceeding k types may be discarded. A stack restores the type set at each branch. Counts include the empty prefix and any prefix discarded at the first excess. The code checks each surviving leaf against the list above, fails on a duplicate or an unexpected leaf, and checks that no predicted pattern is missing. It suppresses sign complements only, leaving (3^(2k+1)+1)/2 possible normalized patterns before pruning. A successful row implies the exact mixed step at that k by the argument above. This numerical search has no Lean certificate.

## A second check for a fixed number of defects

The optional arithmetic experiment in `intervals.py` uses a weaker family of triples. Endpoints are always pair boundaries, and the center may be a pair boundary or the midpoint of a signed pair. Use Python 3 and the C library libz3.so.4. The program writes plain QF_LIA queries under smt/ so they can also be replayed by a separate SMT solver.

```sh
python3 intervals.py 3 4
python3 crosscheck.py
```

For k≥4 each query asks whether some nonnegative gap lengths around a prescribed sign sequence give at most k witnessed types. Reversal and global sign flip preserve the count, giving three sign sequences for three defects and six for four. For the four-plus-sign sequence we exclude the pattern ++ .^(2k−3) ++ handled above. The checked results in results.log are all UNSAT. These arithmetic checks rely on the correctness of the interval translation and solver. They supply evidence for unbounded k at fixed defect count and do not constitute Lean proof certificates.

### Interval derivation

Work in units of whole pairs, with pair indices starting at zero. Partition a selected segment by exactly which signed pairs it contains. No signs gives the interval 1 through floor(longest gap/2) of balanced half-widths in pair units. Otherwise suppose signs i through j occur, with zero-based positions p_i through p_j. Write x=p_i, y=p_j+1 and let L,R be the neighboring clean gap lengths. Set a=x−L, b=y+R. The start lies in [a,x] and the exclusive end in [y,b].

At an even half-length 2m, the center is an integer t. If signs i through w−1 lie to its left and w through j to its right, let [c,e] be the possible center interval. Its lower endpoint is p_(w−1)+1 when the left side has a sign and a otherwise. Its upper endpoint is p_w when the right side has a sign and b otherwise. Require equal sign sums on both sides. Then [a+m,x+m], [y−m,b−m] and [c,e] must have a common integer. This gives precisely

```
max(ceil((y−x)/2), c−x, y−e) ≤ m ≤ min(floor((b−a)/2), e−a, b−c).
```

At an odd half-length 2m+1 centered in sign w, require equal sign sums strictly on either side of w. The endpoints are p_w−m and p_w+1+m. This gives

```
max(p_w−x, p_j−p_w) ≤ m ≤ min(p_w−a, b−p_w−1).
```

In both cases the type is determined by m and the sum z of all signs in the segment. The sum equals the excess of x-letters over y-letters in each half, and z modulo two specifies which formula applies. For each z, sort intervals by their left endpoints with ties broken by index. The contribution of an interval [l,h] is max(0,h+1−max(l,1+all previous right endpoints)). This counts each witnessed type once, even if intervals overlap. The cross-check separately implements the formulas and compares them with direct scans of all sign patterns up to reversal and sign flip for k=4 through 9 and 3,4,5 defects. Only the six excluded four-defect examples survive that finite cross-check.
