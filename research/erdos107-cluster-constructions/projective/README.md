# Projective extension certificates for 26 distinct 32-point configurations

Every general-position set of 33 real affine points containing one of the 26 recorded projective order types on 32 labels contains a convex heptagon. The additional point may be anywhere. The 32 points may vary through all realizations of the indicated projective order type. Relabeling and reflection preserve the result. The general Erdős 107 problem remains open.

Across all 26 starting sets we checked 12,922 affine charts, counted separately for each drawing and up to complement. In 12,885 charts an explicit seven-label witness already lies in convex position. Exactly 37 charts have maximum convex polygon size six. The 26 original charts have previous extension certificates, and the remaining 11 have new exact-rational geometry audits and LRAT proofs. Fifteen of the 26 drawings have only the original heptagon-free chart. The others have precisely two. [Chart receipt](receipt.json) · [Independent geometry audit](audit/receipt.json) · [Original extension proofs](baseline/receipt.json) · [Additional extension proofs](extra/receipt.json)

## Why the check covers projective order types

An affine chart is specified by a linear homogeneous denominator that is nonzero at every old point. Denominator signs multiply the old triangle signs at all three indices, with a common orientation factor from the projective map. Complementary sign masks give the same convexity answers. For 32 points in general position, the dual arrangement of 32 projective lines is simple and has 497 cells. Every cell touches a crossing of two lines. The other 30 signs there are read from the original triple signs, and all four perturbations of the two incident signs occur. Consequently the masks and recharted affine order types are the same for every realization of the original order type. Equivalently, if an abstract reorientation of a realizable rank-three diagram occurs as an affine point set, its signs form an acyclic reorientation, which is one of the enumerated chart masks. This last characterization also follows from strict separation of the signed homogeneous vectors from the origin and the signed circuits of four labels.

The atlas records a pair of zero-based bit masks per line. The first records a chart and the second records a convex seven, with zero used for the 37 exceptions. A subset is convex exactly when every quadruple in it is convex. The independent auditor instead sweeps projection directions, checks the supporting edges of every positive witness, and explicitly computes the maximum convex polygon size in each exceptional chart. [Independent audit method](audit/README.md)

For each exceptional non-original chart, an exact integer matrix gives a rational affine drawing and its orientation was checked on all 4,960 triples. The SAT formula uses the signs of the new point against 496 old pairs. Polar sweep conditions, old triangle conditions, and six supporting-edge clauses for each old convex hexagon are necessary for a heptagon-free extension. Two different geometry programs reconstruct the complete clause multiset. The ASCII LRAT proof certifies unsatisfiability. [Matrices](extra/maps.json) · [New LRAT traces](extra/proofs) · [Earlier affine encoder and derivation](https://github.com/attaboy11/open-math-agents/tree/294af3155b5be731dea76f98f8b3102230daaee0/research/erdos107-eight-point-filter/ext-review)

## Distinguishing the 26 projective classes

The multiset of convex hexagon counts taken over the heptagon-free affine charts is invariant under projective reorientation, relabeling and reflection. This gives 25 distinct multisets. The only coincidence, for the two six-center drawings, is {22,548, 29,848}. For a point p in a heptagon-free chart, count the lines through p and a second point that split the 30 others into groups of eight and 22. Maximizing this number over all vertices and all heptagon-free charts gives **six** for the six-core drawing and **eight** for the weighted drawing. Thus all 26 projective types are distinct. [Invariants](fingerprints.json)

## Replay

The packet includes all 37 ASCII LRAT traces in compressed form. Running from this directory requires Python 3.10+, a C++17 compiler with GMP development files, and the ASCII lrat-check verifier. SAT solving is unnecessary. On these inputs, only the additional chart coordinate files require arbitrary-precision rationals.

```sh
python3 generate.py
python3 audit/verify.py
python3 extra/rechart.py
python3 extra/certify.py --baseline --lrat-check /path/to/lrat-check
python3 extra/certify.py --lrat-check /path/to/lrat-check
python3 fingerprints.py
```

The four-block drawings and their original proofs were produced by the four-block search. The weighted and six-core drawings use the six-center construction of Baek and Balko. The chart enumeration adapts the earlier 33-point projective audit to arbitrary integer 32-point inputs. [Baek and Balko, SoCG 2025, §6.1](https://doi.org/10.4230/LIPIcs.SoCG.2025.13) · [Prior projective audit](https://github.com/attaboy11/open-math-agents/tree/294af3155b5be731dea76f98f8b3102230daaee0/research/erdos107-heptagon/projective)
