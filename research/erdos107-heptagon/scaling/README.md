# Uniform rescaling and translation of one block in the Erdős 107 seed

The input consists of the 33 labeled points in `../translation/{A,F,P}.json`. For one block at a time we replace each of its points $p$ by $s p+T$, with $T=(u,v)$ any real vector and $s$ any nonzero real number. All labels outside that block stay fixed. The three choices overlap: A contains the odd labels, F contains labels 0–3 and 13–24, and P contains labels congruent to 0 or 1 modulo 4. Labels run from 0 through 32. At $s=0$ all points in the selected block coincide. A general-position placement has distinct points and no collinear triple. The question is whether one of these placements has no strictly convex seven-point subset. The seven-point polygon can contain other points of the configuration.

Every general-position member of all six families contains a strictly convex seven-point subset. The final column counts the polyhedral cells on which the compact certificate verified a witness.

| Mask | Scale | Models searched | Full witnesses | Compact witnesses | Verified leaves |
|---|---|---:|---:|---:|---:|
| A | positive | 149 | 778 | 241 | 830 |
| A | negative | 32 | 193 | 45 | 103 |
| F | positive | 127 | 675 | 105 | 167 |
| F | negative | 92 | 500 | 132 | 442 |
| P | positive | 154 | 800 | 197 | 721 |
| P | negative | 62 | 340 | 95 | 243 |

## Exact arithmetic

For an oriented triple with one moving point, cyclically permute it to put the fixed points $p,q$ first. Its determinant is $(q-p)\times(sr+T-p)$. With two moving points $p,q$ first it is $s(q-p)\times(r-sp-T)$. With three moving points it is $s^2$ times their original determinant. With no moving points it is constant. Thus on each half-space $s>0$ and $s<0$, all 5,456 triple signs are signs of affine linear functions of $(s,u,v)$, after division by a strictly positive factor. No bound is imposed on any parameter.

The generator `search.py` asks Z3 for a model in the as-yet-uncovered parameter set. It scales all model coordinates by a positive common denominator and searches the resulting integer configuration for a convex heptagon. The cyclically ordered labels of each discovered heptagon give a new exclusion. In general position, the region missing an ordered convex polygon contains at least one strictly negative triple determinant. If a model has no heptagon and contains a collinear triple, the generator may explicitly exclude that triple's zero plane. A model in general position with no heptagon is saved separately as a candidate.

The independent verifier `check.py` reads only the original endpoints, moving labels, proposed heptagons and any declared collinearities. It calculates the affine coefficients by evaluating the original determinants after four explicit transformations. For each oriented edge it checks that every other polygon vertex lies strictly to its left. This characterizes a convex polygon in the supplied counterclockwise order. A feasible model for the simultaneous negations would miss all supplied heptagons in general position. An unsatisfiable system therefore proves that every general-position placement in the signed half-space has a heptagon. Z3 runs over exact real linear arithmetic. The verifier extracts an unsatisfiable core of witness polygons and checks that core again.

## Reproduction

Use Python 3 with `z3-solver` available, and preserve the sibling directories `translation` and `translation-review`. The latter supplies a second, exhaustive convex-hull search for any proposed heptagon-free configuration. For example, from this directory run

```sh
python search.py ../translation/F.json 1 F-positive.json
python check.py F-positive.json --compact F-positive-core.json
python check.py F-positive-core.json
```

Use `-1` for negative scales. The compact core JSON needs only its matching original translation input and `check.py` for an UNSAT replay. Each record includes a SHA-256 digest of that original input. The matching `*-receipt.json` records the complete certificate digest, solver version and core size. Different models or solver versions may give a different covering family.

This experiment can exclude this single-block family from a search for a 33-point counterexample. Applying different transformations to overlapping blocks requires a separate argument.

## Solver-free replay

`polycheck.py` independently rebuilds every oriented edge constraint from the coordinates and seven labels and partitions a rational box by these planes. In each orthant, a nonempty full-dimensional cell of the plane arrangement has a pointed closure and a vertex. Including the coordinate planes, Cramer's rule bounds every coordinate of every such vertex by $6H^3$, where $H$ bounds the absolute primitive integer coefficients. The half-box of width $6H^3+2$ therefore intersects the interior of every cell. Each cut and containment test in the verifier uses exact integer or rational arithmetic. A cell lies inside a witness's closed oriented half-spaces only when every general-position point of that cell satisfies all of the witness's strict edge inequalities. Lower-dimensional boundaries of the test are covered by continuity of triple signs near any general-position configuration.

```
python polycheck.py F-positive-core.json
```

The same conclusion applies to moving the complement of any one listed mask by a common nonzero uniform scale and translation. Applying the inverse transformation to the entire configuration reduces that case to the certified one-block motion and preserves convexity.
