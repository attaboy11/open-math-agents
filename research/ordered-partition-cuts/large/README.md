# Exact mass for the supplied 32-element census

The normalized clipped demand and raw supply both total **110,661,531,594**. The cap is the rational number 110523711088219292/110339065093984667. The Lean calculation checks the 253 ratio entries and the arithmetic on all 1,725 supplied classes, whose multiplicities add to 20,160,075 coarse profiles. The two table files originate from the earlier complete enumeration of the cut graph. Certifying in Lean that every class has exactly its listed multiplicity and proving the inequalities on the 181,440,675 edges remain separate obligations. [Earlier enumeration](../../three-targets-dec03/ordered-partitions/README.md) · [Lean proof](Mass32.lean) · [Checker receipt](check.log)

From this directory with Python 3 and Lean 4.33.1, run the following commands.

```sh
python3 emit.py | cmp - Mass32.lean
lean -j1 Mass32.lean
```

The kernel reports no axioms for the ratio and census-sum declarations. The final equality of rational numbers uses the three standard registry axioms.
