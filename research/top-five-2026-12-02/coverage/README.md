# Can one checked 29-point core cover other deletion cases?

Only the original case matched. Among the 79,360 labeled 29-point subsets of the 16 archived 32-point backgrounds, the certificate for walk-1 minus labels 0, 15 and 31 covered **one deletion case**, with **zero additional cases** on walk-1 and **zero additional backgrounds** under the two tested label orders. Its one match used increasing labels and preserved the signs. Deletion labels are zero-based.

A matching subset would inherit the earlier theorem: every general-position 33-point configuration that contains this order type has a convex heptagon. For each possible three-label deletion, we mapped the ordered reference labels to the remaining labels in either increasing or decreasing order. We allowed either preservation of every triangle orientation or reversal of all signs. There were 4,960 deletions per background and 158,720 ordered candidate mappings in total. Each triple is noncollinear and therefore its sign uniquely determines the only possible global reflection sign once the mapping is fixed. There are 3,654 increasing triples among 29 labels. This experiment leaves permutations outside the two tested orders unexamined.

The scripts use Python 3 and the standard library. Point the first argument at the original archive's `points` directory. The original [point files](../../erdos107-order-type-extensions/points) are available in this fork.

```sh
python3 match_core.py ../../erdos107-order-type-extensions/points receipt.json
python3 crosscheck.py ../../erdos107-order-type-extensions/points receipt.json crosscheck.json
```

The first checker computes exact signed determinants once for each input and uses an alternating table. The second computes determinants directly from coordinates, screening candidates by 27 consecutive triple signs, allowing global reflection. It compared all 3,654 signs for the 54 surviving ordered candidates, reproducing the same unique match. The receipts record the input hashes, hash of the certified reference core and its existing CNF and LRAT proofs, and the separate results for every background.
