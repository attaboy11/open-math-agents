# A complete eight-label filter for the ordered planar search

An ordered signature specifies whether each of the 56 triangles turns left or right, with the eight labels in increasing horizontal order and no three collinear. There are 1,232,944 signatures satisfying four-point consistency. Exactly 96 of these are impossible with straight points in that order. A set of 64 seven-sign exclusions detects exactly those 96. This supplies a complete realizability check on eight ordered labels and a necessary condition for any longer point set. [Full census](census.json) · [Rules and all 96 signatures](eight-rules.json)

The completeness conclusion relies on the published classification of uniform rank-three oriented matroids on nine elements. Among their 4,382 projective reorientation classes, the Ringel class is the sole nonrealizable one. Earlier literature also gives the eight-line Euclidean classification up to rotation. Our work translates this into an executable test in the exact labeled convention of the #107 search and checks the finite counts. The arbitrary-coordinate argument, source references and proof boundaries are in the [mathematical review](review.md). [Fukuda, Miyata and Moriyama](https://doi.org/10.1007/s00454-012-9470-0) · [Roch, Theorem 2.24](https://page.math.tu-berlin.de/~roch/files/diss_draft.pdf#page=47)

For every increasing-x drawing, placing an extra point sufficiently high and to the right makes the 28 new triangle signs positive. Among the nine-label Ringel tables, exactly 96 have this terminal-positive form. In the converse direction the ordered-affine normalization recovers the specified increasing x-order from any vector realization of the extended signs. Lean checks the high-point and chart theorems. The published global classification is an external mathematical input. [High-point theorem](../high/README.md) · [Affine-chart proof](ReviewChart.lean) · [Independent chart proof](chart/README.md)

## Apply to a candidate

With Python and a C++17 compiler, scan all eight-label restrictions of a complete candidate. The first command below reports the two impossible restrictions of the archived 32-label Boolean model. The second tests all 13,884,156 eight-label restrictions of an actual 33-point drawing, with zero exclusions. If an impossible restriction occurs, the output contains seven signed literals defining a blocking clause in the original encoder's variable numbering. The optional `--append BASE_CNF OUTPUT_CNF` appends only clauses violated by that candidate. The solver-model input expects `v` lines containing the one-based lexicographic ordered triple variables. The scanner assumes the existing search enforces four-label packet consistency. On the 32-label example, the decoder and clause writer were also exercised using the complete 32,746-variable DIMACS assignment. All 416,936 earlier clauses were satisfied and both appended clauses rejected it. [End-to-end replay receipt](append-receipt.json)

```sh
python3 separate.py --orientation ../composition/n32.json
python3 separate.py --drawing ../extension/compact.points
python3 separate.py --points 33 --solver-model candidate.out --append base.cnf next.cnf
```

To check the census and the complement without a SAT solver, run `python3 census.py`. The C++ program grows every packet-consistent sign assignment one triple at a time and checks the 64 short rules against the full 96-entry list. The independent matching computation on 32 points is in the [model audit](../composition/audit/README.md).

## Combining the eight- and nine-label checks

Of the 7,464 nine-label signatures in the projective Ringel orbit, 5,484 have no forbidden eight-label restriction, and 1,980 have exactly one. Conversely, the 32-label model contains a nine-label signature outside the orbit with two forbidden eights. Both families therefore add exclusions. Nine-label ordered realizability with arbitrary prescribed horizontal order remains a distinct question. [Explicit words and counts](overlap.json) · [Known ten-element obstruction](../literature/Ringel-and-ordered-realizability.md)

For the unrestricted 33-point comparison, applying the 64 rules to 62 arithmetic progressions of eight indices added 3,968 clauses without introducing variables. Three matched runs per encoding reached their approximately 10,000-conflict budget, all with outcome UNKNOWN. The timings and decisions vary with seed. The global solve-rate effect remains unestablished. [Paired trial](paired.json)

```sh
python3 ../previous/benchmark.py --prepare build
python3 apply.py build/filtered.cnf build/with-eight.cnf
python3 paired.py build/filtered.cnf /path/to/cadical
```

For source regeneration, use `python3 project.py ../orbits/orbit-clauses.json ../orbits/previous-clauses.json ../orbits/tables.txt`. The source row in each short rule identifies a previously verified nine-slot proof and the position and height choice of the additional point. All rows in the selected cover have seven signed literals. Optimality of the cover was outside the computation.
