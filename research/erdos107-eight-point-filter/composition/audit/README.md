# Independent audit of the 32-label Boolean model

Run `python3 verify.py` with Python 3.8+ and a C++17 compiler. The program reads the model and three accompanying JSON files in the parent directory, builds in a temporary directory, and prints the saved `verification.txt` output. It uses neither a SAT solver nor the composition and chain algorithms used to find the model.

* There are 17,088 convex six-subsets and zero convex seven-subsets among all 3,365,856 seven-subsets. For each sorted four-label subset (a,b,c,d), the checker takes the four signed cofactors (+bcd, −acd, +abd, −abc). A one-against-three sign partition places its singleton inside the triangle of the others. A set is convex exactly when it contains no such four-subset. The table has 16,368 such four-subsets.
* Each of the four earlier ordered rules has zero hits across all 28,048,800 increasing nine-label subsequences. The 48 arithmetic-progression subsequences also have zero hits.
* The checker confirms the ordered sign packet condition on all 35,960 four-subsets and the rank-three Grassmann–Plücker sign condition for each pivot of each five-subset (1,006,880 tests).
* Zero-based positions 0,1,2,3,4,6,7,8,9 give all 84 signed triples of the reported reindexed, reoriented nine-label Ringel table. More directly, the checker takes each of the nine three-term bracket identities on those positions. Two signed product terms have the same sign and the third the opposite sign, forcing a strict inequality of nonzero product magnitudes. After multiplying these nine strict inequalities, the powers of all 18 occurring bracket magnitudes agree on both sides. This contradicts a realization.

The certificate separates the older four forbidden patterns from the nine-guard test at 32 labels. The table is an abstract sign model. Its certified impossibility of straight-line realization leaves the 33-point Erdős–Szekeres question open.

## Eight-label rules and nine-label orbit

Run `python3 restrictions.py` with the `eight/eight-rules.json` and `orbits/tables.txt` inputs in their sibling directories. The independent verifier enumerates every eight- and nine-subset and tests exact ordered sign strings for membership. It also checks the 64 shortened eight-label conjunctions and cross-checks all extensions of the two eight-label hits without using its C++ signature lookup. The input digests and counts are in `restrictions.log`.

Exactly 2 of 10,518,300 eight-subsets hit any of the 96 exact signatures. The shortened rules give the same two hits on this model. Using zero-based labels, they are (0,1,2,4,5,7,8,9) and (0,1,2,4,6,7,8,9), corresponding to listed signatures 41 and 40.

| Among all increasing nine-subsets | Count |
|---|---:|
| Hits a nine-label orbit signature, contains exactly one forbidden eight | 46 |
| Outside the nine-label orbit, contains both forbidden eights | 1 |
| Outside the nine-label orbit, contains neither | 28,048,753 |

The sole nine-subset containing both is their union (0,1,2,4,5,6,7,8,9). All 46 orbit hits occur among the 47 nine-subsets containing a forbidden eight. Thus on this particular model the eight-label test detects one further nine-subset.
