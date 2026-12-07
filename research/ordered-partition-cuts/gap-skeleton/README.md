# Compressing the 32-element mass census

Lean now proves that there are exactly 25,988 distinct realized shapes and reindexes the native clipped demand sum over them. [Formal source, dependency order and audits](formal-README.md) · [Independent native-composition examples](verify_examples.py)

For the rank with 23 coarse blocks, this program reproduces all 1,725 rows of the published weighted census using 25,988 gap patterns. Those patterns represent every one of the 20,160,075 coarse compositions. All arithmetic and multiplicity comparisons use integers or exact fractions.

A composition of 32 into 23 positive parts has nine units of excess. Record its ordered parts greater than one and which of the gaps around or between those parts contain at least one 1. Suppose there are `r` nonunit parts and `q` occupied gaps. The excesses of the nonunit parts sum to nine. There are `23-r` unit parts, so exactly `binom(23-r-1,q-1)` compositions have this pattern. Assigning positive gap lengths summing to `23-r` is a bijection with its completions.

Write the normalized weight as a fixed scale divided by the product of the part factorials. For a fine composition, dividing the weight after merging adjacent parts `a,b` by its original weight gives `1/binom(a+b,a)`. Hence the row ratio of the fine weight to its total coarse-neighbor weight equals the reciprocal of the sum of these pair costs. The coarse weight depends only on the ordered nonunit parts. Deleting extra ones from an occupied gap removes exactly one `(1,1)` pair per deletion. Their total contribution to the original pair sum is therefore determined by the pattern and the number of unit parts. Splitting a nonunit part into two adjacent parts replaces only its two surrounding pairs, with missing endpoint pairs having zero cost. Its immediate neighbors are also determined by the pattern. Every completion consequently has the same coarse weight and multiset of all nine fine-neighbor ratios.

The code reconstructs this distribution from compositions of the surplus and binary gap choices, compares every resulting class count to the earlier full enumeration, and gives a digest invariant under row order. The 253 published ratio entries serve as rational identifiers. Reproduce the comparison with Python 3.

```sh
python3 census.py ../large
```

The checked scalar arithmetic on the published histogram is in the adjacent `large` directory. The gap-pattern enumeration is independently tested Python. A Lean proof of its counting identity and the large-rank edge inequalities remain open. The original incidence enumeration and the external large-rank electrical verification are in [the earlier ordered-partition research](../../three-targets-dec03/ordered-partitions/README.md).
