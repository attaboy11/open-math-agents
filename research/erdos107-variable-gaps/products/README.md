# Ringel’s nine-point obstruction as a filter for the 33-point search

Nine strict comparisons between products of signed triangle areas rule out the published Ringel sign table for straight points. A Lean proof checks the determinant identities and their contradiction. With the necessary orientation constraints on each set of four labels, the same certificate also rules out seven other sign tables in the same nine-label order. Four clauses suffice to exclude all eight. Adding those clauses to a 33-point search gave an inconclusive result in one paired trial. [Lean proof](lean/README.md) · [Four clauses](small-clauses.json) · [Benchmark receipt](bench.json)

## From the known obstruction to four clauses

Gerhard Ringel introduced the nonstretchable arrangement in 1956. Jeremy J. Carroll publishes two labeled projections and discusses a final-polynomial proof. The reconstruction here derives the same 84 orientations from each projection. A prior Lean proof by @techno-optimist also uses this sign table and gives a different certificate. The present experiment concerns the derived clauses and their use in a solver. [Projections, conventions, original references and prior Lean proof](sources/README.md) · [Carroll’s paper](https://arxiv.org/abs/0704.3424)

For a fixed pivot, the Grassmann–Plücker relation expresses a signed sum of three products of triangle areas as zero. If two terms have the same sign, the magnitude of the third strictly exceeds each. In the nine comparisons selected here, the multiplicities of every triangle magnitude agree on the two sides. Multiplying the comparisons would make a positive number strictly greater than itself. The Lean proof uses logarithms to add the comparisons. Thirty-five signed triangles from the Ringel table imply the required signs. [Comparison certificate](best.json) · [Kernel audit](lean/audit.log)

Among nine labels there are 84 ordered triangle signs and 126 sets of four labels. For each set of four, the orientations of its four triples in lexicographic order may change sign at most once. Exactly eight sign tables obey this necessary condition and activate the nine-comparison obstruction. The complete count is independently checked by excluding those eight assignments and verifying an LRAT refutation. Four shorter exclusions use 8, 8, 9 and 9 orientation literals. Each has its own LRAT proof relative to the four-label condition and the geometric obstruction. The simplification procedure does not establish minimum lengths. [Eight assignments](negative-signatures.txt) · [Short exclusions](small-clauses.json)

For 33 labels the encoder applies each exclusion to 52 nine-term arithmetic progressions of label **indices**, for 208 added clauses and zero new variables. The horizontal coordinate gaps remain arbitrary. The baseline assigns signs to increasing triples and propagates cup and cap chains to exclude a convex heptagon. Its source is a byte-for-byte copy of the earlier encoder, using its four-clause packet option. A model of this SAT relaxation would still require a realization by actual points. [Baseline source in the previous archive](https://github.com/attaboy11/open-math-agents/blob/f3e9fb0d251d04b97ffe01d356d937e9a3ab981a/research/erdos107-order-type-extensions/unrestricted/encode.py) · [Clause generator](compress.py)

An independent standard-library verifier reads the inequalities directly from the checked Lean source, reconstructs the Boolean meaning of the clauses, replays all five proof traces and checks their mapping to the full encoding. Three deliberate errors were caught. An additional test exercised all 208 clauses on each of 18 actual point sets, using integer determinants. [Independent audit and instructions](compression-audit/README.md) · [Sample drawing results](sample-drawings.json)

## Single paired benchmark

CaDiCaL 2.1.2 ran once on each formula with seed 107 and a budget of 50,000 conflicts. Both runs exhausted the budget with status **UNKNOWN**. The roughly two-second difference in these measurements does not establish a speedup or an increased solve rate. [Solver receipt](bench.json)

| Measurement | Baseline | With 208 exclusions |
|---|---:|---:|
| Variables | 36,090 | 36,090 |
| Clauses | 474,634 | 474,842 |
| Conflicts | 50,000 | 50,000 |
| Decisions | 209,968 | 207,216 |
| Propagations | 156,341,629 | 155,853,246 |
| Wall seconds | 42.076 | 39.998 |

## Reconstruct and replay

Run the following commands from this directory with Python 3.11 or later. Reconstructing the benchmark inputs and the five small LRAT inputs uses the standard library and the supplied certificate files.

```sh
python3 benchmark.py --prepare build
python3 count_guard.py --replay negative-signatures.txt --out-dir build
python3 compress.py --replay --out-dir build
```

The first command verifies the full DIMACS files, including the original baseline header padding and clause order. It checks SHA-256 `37190f8589721c7ba174d7d29e1fe51486c02d219bf2d12ce1f2987e79287ea4` for the baseline and `0cd2c0fe8c4817652b050288851f034d85c3cc9f693e27484a644a651d81763a` for the filtered formula. To repeat the matching conflict-budget trial with CaDiCaL 2.1.2 on PATH, run

```sh
python3 benchmark.py cadical build/baseline.cnf build/filtered.cnf --out build/bench.json
```

With Marijn Heule’s `lrat-check` on PATH, replay the five proofs against the reconstructed formulas. A successful check prints `c VERIFIED`. The tested checker was built from commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` with `cc -std=c99 -DLONGTYPE -O2 lrat-check.c -o lrat-check`. [Checker source](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c)

```sh
for name in count clause-0 clause-1 clause-2 clause-3; do
  lrat-check "build/$name.cnf" "$name.lrat" || exit 1
done
```

## Repeat the discovery

The discovery run used NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and python-sat 1.9.dev25 with its CaDiCaL 1.9.5 backend. The stand-alone benchmark uses CaDiCaL 2.1.2. The first two commands below recover a strict-product contradiction and reduce it to nine comparisons. The next two enumerate its eight assignments and greedily shorten the exclusions. Allowing the optimizer or SAT library to choose a different candidate can change the discovery output. The replay above tests the archived certificates directly.

```sh
mkdir -p build/discovery
python3 gap_order.py ringel-input.json --mode plucker --out build/discovery/plucker.json
python3 shorten.py --input ringel-input.json --seed-certificate build/discovery/plucker.json --out build/discovery/best.json
python3 count_guard.py --certificate build/discovery/best.json --out-dir build/discovery
python3 compress.py --discover --certificate build/discovery/best.json --signatures build/discovery/negative-signatures.txt --out-dir build/discovery
```

The source-table reconstruction and Lean replay have their own instructions and version information. [Reconstruct the sign table](sources/README.md) · [Rebuild the Lean proof](lean/README.md)
