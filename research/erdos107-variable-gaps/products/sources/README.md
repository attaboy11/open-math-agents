# Nine-wire Ringel instance

[`ringel.json`](ringel.json) gives all 84 signs and one wiring word for Ringel’s uniform rank-three nonstretchable arrangement. The labels 0 through 8 are in the order used for increasing abstract x-coordinate. Every triple entry has the form `[i,j,k,sign]` with `i<j<k`. For a hypothetical straight realization, +1 would mean that the triple is counterclockwise.

Gerhard Ringel introduced the arrangement in “Teilungen der Ebene durch Geraden oder topologische Geraden,” *Mathematische Zeitschrift* 64 (1956), 79–102. Jeremy J. Carroll’s Oriented Matroids project publishes labeled sign tables for two projections. The HTTP timestamp for the projection-0 page is September 8, 2013. Carroll also discusses nonstretchability and a final polynomial in his 2007 paper. [Projection 0](https://oriented.sourceforge.net/examples/ringel-0.html) · [Projection 7](https://oriented.sourceforge.net/examples/ringel-7.html) · [Carroll, 2007](https://arxiv.org/abs/0704.3424)

Each projection provides 56 signed triples away from its designated line at infinity. Its ordered list of the eight remaining lines supplies the other 28 signs: if wire a precedes b in this list, the sign of (infinity,a,b) in the displayed orientation is positive. Antisymmetry sorts each triple into increasing label order. The projection-7 table identifies wire 8 as reoriented, so the reconstruction flips exactly the signs involving that wire. The two reconstructions agree on all 84 entries. The archived Lean table of @techno-optimist (July 21, 2026) also agrees on every entry. Its nonstretchability proof uses 18 entries. [Lean table and proof](https://github.com/techno-optimist/erdos-frontier-atlas/blob/acb2aba3fbe7c65e4d6c465c5f4d688e19e4c6a4/certificates/ringel-nonstretchability/lean/RingelNotStretchable.lean#L307-L392)

The wiring word certifies the order convention. Start with wires 0 through 8 from top to bottom. Each number in `adjacent_swaps_one_based` swaps wires at that position and the next. All 36 pairs cross exactly once, and the final order is reversed. With the duality sending (xᵢ,yᵢ) to the line of height xᵢt−yᵢ, the crossing time of i and j would be their secant slope. For each i<j<k a positive triple therefore orders crossings ij, ik, jk, while a negative triple reverses that sequence. The generated wiring respects all 84 orders, and its 126 four-element packets each have at most one sign change. The wiring certifies an abstract pseudoline order. Ringel’s theorem rules out a straight realization.

Run `python3 extract.py` alongside the two HTML snapshots to reconstruct the JSON. The optional `--lean-source FILE` compares the full `chiSorted` declaration with the reconstructed table. A successful run produced JSON SHA-256 `512f2cef7b14ecc1fe04b21a64312190ab980c955f53ccac654adcb8f0aff202`. [Reconstruction script](extract.py)

Fetch the two original HTML tables from Carroll before running the optional extraction step.

```sh
curl -fsSL https://oriented.sourceforge.net/examples/ringel-0.html -o carroll-projection-0.html
curl -fsSL https://oriented.sourceforge.net/examples/ringel-7.html -o carroll-projection-7.html
python3 extract.py
```
