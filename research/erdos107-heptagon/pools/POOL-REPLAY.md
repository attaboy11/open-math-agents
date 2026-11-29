# Finite height pools for the 33-point Erdős–Szekeres problem

For every integer column i from 0 through 32, choose one of the listed integer heights y and place the point (i,y). In the four-height and five-height pools, each full choice contains three collinear points or a strictly convex seven-point subset. Thus every general-position choice in either pool has a convex heptagon. The options are specific to each pool. The file counts cover assignments within each pool; the two counts can overlap.

| Heights per column | Assignments | Geometric boxes | Convex-heptagon boxes | Collinearity boxes |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 73,786,976,294,838,206,464 | 74,481 | 74,442 | 39 |
| 5 | 116,415,321,826,934,814,453,125 | 251,044 | 250,958 | 86 |

Each box specifies which height options are allowed independently in certain columns and permits every option in the other columns. The witness is either three collinear labels or seven labels in counterclockwise order. For a heptagon, the verifier checks that each of the five other vertices lies strictly to the left of each directed edge. For a collinear triple it checks that both the minimum and maximum determinant are zero. All comparisons are exact: the orientation determinant equals (k−j)yᵢ+(i−k)yⱼ+(j−i)yₖ. Its extrema follow by choosing the largest or smallest permitted height independently in each of the three distinct columns. There are 8,783,702 determinant-extremum checks for the five-height certificate.

The verifier uses binary-encoded height indices in each column. It excludes out-of-range codes. One auxiliary Boolean variable per distinct allowed subset records membership, enforced by an implication for every legal code. For every geometric box the verifier adds a clause requiring at least one of its restrictions to fail. An unsatisfiable result proves that every height assignment is covered. The generating search used a different, one-hot encoding with CaDiCaL. The independent verifier uses the binary encoding with MiniSat 2.2; the compact five-height file was separately replayed with Glucose 4.

## Replay

Install [python-sat](https://pypi.org/project/python-sat/) into a Python environment, then run the following commands from this directory. These are fresh solver replays; no prior solver verdict is assumed.

```sh
python replay_pool.py cert4.json.gz
python replay_pool.py cert5.json.gz
python replay_pool.py cert5.json.gz --solver glucose4
```

The compact five-height certificate is 1,789,246 bytes; SHA-256 `e374905baed933e318173cb09a4656dd9942c0e7c9624670a7546c0fb8f00e8b`. It is generated from `combined5-final.json` by removing 353 duplicate boxes and indexing the witness labels once in a dictionary. Each box record begins with its witness index, followed by restrictions encoded as (column × 256 + allowed-height bit mask). The [verifier](replay_pool.py) also reads the original four- and five-height schemas. [Four-height receipt](receipt4-independent.json) · [Five-height source receipt](receipt5-independent.json) · [Five-height compact replay](receipt5-compressed.json)
