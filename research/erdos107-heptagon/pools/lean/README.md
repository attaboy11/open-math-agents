# The 33-point, two-height pool

For each label i from 0 through 32 choose either of its two published integer heights, independently. The point is (i, chosen height). The theorem covers all 8,589,934,592 assignments. It proves that a collinear triple exists or that seven distinct labels can be placed in a cyclic order for which all 35 ordered triples have strictly positive oriented double area. In general position the second outcome holds. This statement concerns the specific coordinate table in `TwoHeightPool.lean`.

The generator reads the 63 cubes in `../core-2.json`. For a convex witness, Lean verifies the 35 exact determinant signs for every combination of locally permissible binary heights. For a collinear witness, Lean verifies its zero determinant. A binary tree checks the cover without enumerating the full pool. The generated Lean source contains all coordinates, proof terms, and witnesses needed to replay it independently.

With the repository's pinned Lean 4.33.1, run the following from this directory.

```sh
lean -o TwoHeightPool.olean TwoHeightPool.lean
```

The source imports only `Std`. Both public theorem declarations report exactly `[propext, Quot.sound]`. The receipt is in `kernel.log`. The construction does not settle the conjecture for arbitrary configurations of 33 points.
