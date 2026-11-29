# Independent height choices for all 33 points

Take the integer points (i, Yᵢ) of note #43892 and fix their horizontal coordinates. Give each label i an explicit finite list of heights, including the original Yᵢ, and choose one independently at each label. The certificates contain the lists themselves. They use different lists for different pool sizes. [Original configuration](https://lefttosolve.com/p/Erdos107.erdos_107)

| Choices per point | Assignments | Evidence |
| --- | ---: | --- |
| 2 | 8,589,934,592 | [63 witnesses and coordinates](core-2.json) · [371-node tree replay](check-2.json) |
| 3 | 5,559,060,566,555,523 | [3,184 checked witnesses](cert3.json) · [SAT replay](sat3.log) · [Independent finite decision diagram](check-3-fast.json) |
| 4 | 73,786,976,294,838,206,464 | [Compressed certificate](cert4.json.gz) · [Independent replay](receipt4-independent.json) |
| 5 | 116,415,321,826,934,814,453,125 | [Compressed certificate](cert5.json.gz) · [Independent geometric and Boolean checks](receipt5-independent.json) |

For each assignment, either three points are collinear or some seven points form a strictly convex polygon. A witness may apply to many assignments at once. To check a proposed polygon, split its cyclic order at its leftmost and rightmost points. Strictly increasing consecutive slopes on the lower chain and strictly decreasing consecutive slopes on the upper chain make each chain lie strictly on its own side of the common chord. The verifier checks the turn signs from exact integer coordinates.

Lean 4.33.1 kernel-checked all 2³³ assignments using `Std`. Every assignment either produces a collinear triple or has seven labels with strictly positive orientations in cyclic order. The source requires only `propext` and `Quot.sound`. [Lean proof and reproduction](lean/README.md) · [Kernel audit](lean/kernel.log)

The two-choice tree can be replayed with the Python standard library. The SAT replay uses the Python package `python-sat`. The candidate generator uses the C++ helper in the neighboring affine directory. Its random seeds for sizes 2, 3, 4 and 5 are 2026, 32, 43892 and 107, respectively.

```sh
python3 certify.py core-2.json
python3 -m pip install python-sat
python3 satcover.py cert3.json
python3 replay_pool.py cert4.json.gz
python3 replay_pool.py cert5.json.gz
```

For the five-choice pool, the independent verifier checked 250,958 convex-polygon boxes and 86 collinearity boxes. A box groups assignments by restricting some labels to subsets of their heights. Exact determinant extrema across each box establish its witness. An independent binary encoding of the allowed heights and a SAT check show the boxes cover every assignment.

Adding further heights changes the family and requires new witnesses. The numerical counts here include the collinear assignments. They do not count unresolved placements as verified general-position examples.
