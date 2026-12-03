# A nearby duplicate always creates a heptagon in 14,707 tested order types

For **14,707 distinct labeled, heptagon-free 32-point order types**, choose any existing point p and adjoin a sufficiently close, distinct point q in general position. The resulting 33-point set contains a convex heptagon. This holds in every realization of each tested order type. The sufficiently small neighborhood can depend on the realization and the pivot. The count allows different labelings of one unlabeled type.

We regenerated the four-block walk without changing any random choice. The set of 14,707 includes every new heptagon-free orientation vector scored in that walk. It excludes its starting vectors. The check covers 470,624 choices of pivot and **29,178,688 directed angular sectors**. Every sector has an explicit witness. This conclusion concerns near-duplication; the parent directory provides separate all-placement proofs for 24 retained backgrounds.

## Geometry

At each pivot p, the 31 lines through p and the other old points cut its neighborhood into 62 open sectors. Exact boundary directions put q on a line with two old points and violate general position. Choose an old strictly convex hexagon with p as a vertex and immediate neighbors a and b. All four supporting lines not incident with p retain their interior-side sign for sufficiently close q. The new point is exterior to exactly one of the two incident edges precisely when the rays pa and pb give the same side sign against q. In that sector the seven-point subset consisting of this hexagon and q is strictly convex.

The primary search sorted all 62 rays by integer determinants. A cached hexagon was used only after checking all six of its supporting edges in the current drawing. On missing sectors it examined six-subsets containing the pivot until every remaining sector had a witness. The final dictionary contains 6,789 family-indexed hexagon cycles. A witness may serve several directions and drawings.

The independent checker ignores the claimed cyclic order in the dictionary. It recomputes each needed six-point hull and its actual neighbors. It tests the direction immediately counterclockwise of each positive old ray pj: for any other old ray pa its side is the sign of the exact determinant [paj], and the side against pj itself is positive. In the antipodal sector every side sign reverses, preserving equality for each neighbor pair. All 14,589,344 such sector pairs were separately covered. The angular order and the supporting-edge signs use only triple orientations, giving the order-type conclusion.

## Replay and six-center certificate

From the parent four-block research directory, run

```sh
python3 small-splits/audit.py
python3 small-splits/six-type/replay.py /path/to/lrat-check
```

The first command uses the parent `backgrounds.cpp`, `assemblies.txt` and `walk.json` together with the local files `independent.inc`, `result.json` and `witnesses.txt`. It compiles in a temporary directory and compares the regenerated walk receipt. The optional discovery source consists of `instrument.py` and `scan.inc`.

The separate `six-type/` proof concerns the independent six-center construction from `six-core/compact.json` (the Valtr construction described by Baek and Balko). Its 32 points have 29,848 convex hexagons. A 185,968-clause geometry-audited unsatisfiability certificate proves that every realization forces a convex heptagon after any general-position insertion. The named weights and 32-point construction should be credited to the construction source. The 24 four-block backgrounds and the companion weighted background have different hexagon counts, so this is a 26th inequivalent certified type in this run. The independent `minimizer.json` records the full convex-subset profile of an attaining 33-point drawing. [Baek and Balko, §6.1](https://doi.org/10.4230/LIPIcs.SoCG.2025.13)
