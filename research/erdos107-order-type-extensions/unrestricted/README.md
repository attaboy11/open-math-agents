# A search on all 33-point configurations

All 5,456 increasing triples have free orientations after the labels are placed in horizontal order. For each four-tuple, orientations in lexicographic order may change sign at most once. The encoder tracks convex and concave chains ending on a given edge. Two such chains with common endpoints and lengths summing to nine produce a convex heptagon. A heptagon with all internal vertices on one side of its extreme chord is a single seven-point chain. A satisfying orientation assignment would still need verification by straight-line realization.

Two 90-second single-core runs with CaDiCaL and seed 107 both returned unknown. The original formula had 638,314 clauses. An axiom-free Lean equivalence allowed the second run to use 474,634 clauses with the same 36,090 variables. Peak memory fell from 166.79 MB to 142.19 MB. The changed search explored a different sequence of decisions and identified no counterexample. [Trial receipts and counts](comparison.json) · [Lean equivalence](Packet.lean)

Every one of 74 integer-coordinate controls matched the answer obtained by enumerating convex hulls. Unrestricted quadrilateral tests reproduced the threshold of five and pentagon tests reproduced nine. [Small control cases](optimized-small-check.json)

The ZIP includes the source for both exact encodings, solver logs, small controls, CNF hashes and an independent replay command. Extract it into an empty directory, then run python3 replay.py to regenerate and check both formula hashes. [Source and receipts](unrestricted-comparison.zip)
