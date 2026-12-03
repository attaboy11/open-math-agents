# Ordered nine-point signatures of the Ringel arrangement

The four earlier exclusions detect eight ordered presentations of the Ringel obstruction. Exhausting the signed permutations of the same arrangement gives **7,464 distinct nine-point orientation tables** that satisfy every four-label packet condition. **7,456 pass all four earlier exclusions.** Each table has a concrete permutation and reorientation witness. A set of 4,462 additional short clauses excludes exactly those remaining tables together with the previous four clauses. The result concerns this known nonstretchable arrangement in different labeled presentations. [Exact counts and a witness](orbit-summary.json) · [Previous certificate and credits](https://github.com/attaboy11/open-math-agents/tree/4736169fa5e71db03e2d6a39991cbd2eadccf04a/research/erdos107-variable-gaps/products)

## What was counted

An ordered table has one sign for each increasing triple of the labels 0 through 8, in lexicographic order. On each of the 126 increasing quadruples, the signs of the four triples must change at most once. This is a necessary condition for planar points labeled from left to right.

For a permutation $p$ from new labels to source labels and nine independently chosen signs $e_i$, form the table
$$
  S(i,j,k)=e_i e_j e_k\,\chi(p_i,p_j,p_k),
$$
where $\chi$ changes sign under an odd permutation of its arguments. Different signed transformations can give identical tables. A simultaneous global sign change is included by negating all nine $e_i$.

| Quantity | Count |
|---|---:|
| Signed transformations tested | 185,794,560 |
| Label permutations admitting at least one four-packet-compatible reorientation | 9,900 |
| Compatible signed transformations | 22,392 |
| Distinct compatible tables | 7,464 |
| Compatible transformations per resulting table | 3 |
| Achievable by relabeling alone | 518 |
| Achievable by relabeling and allowing a global orientation reversal | 1,036 |
| Requiring a nonconstant label reorientation even with global reversal allowed | 6,428 |
| Distinct tables caught by the previous four clauses | 8 |

The C++ enumerator checks all $9!$ permutations and all $2^9$ bit masks. On a quadruple, the product of the four vertex signs is common to every triple up to the sign of its omitted vertex. A lookup table intersects the masks that satisfy each quadruple. A separate Python verifier reconstructs every stored signature from its stated witness and checks all 126 packets directly. [Enumerator](orbit.cpp) · [Independent witness verifier](verify.py) · [All tables, permutations, flip masks and multiplicities](tables.txt)

## Why every table is impossible for straight points

Gerhard Ringel introduced the arrangement in 1956. Jeremy J. Carroll published the two sign projections used in the previous archive. A prior Lean proof by @techno-optimist independently verifies the known obstruction. Here we use the previously kernel-checked nine-comparison Grassmann–Plücker certificate. It applies to arbitrary affine real points, without an assumption about their label order. [Original projections, bibliography and prior Lean proof](https://github.com/attaboy11/open-math-agents/blob/4736169fa5e71db03e2d6a39991cbd2eadccf04a/research/erdos107-variable-gaps/products/sources/README.md) · [Nine-point theorem](https://github.com/attaboy11/open-math-agents/blob/4736169fa5e71db03e2d6a39991cbd2eadccf04a/research/erdos107-variable-gaps/products/lean/Ringel.lean)

Each of the nine hypotheses asserts that two signed products in a pivoted three-term bracket identity have the same sign. Their sign comparison involves four brackets. The pivot occurs four times and each other participating label occurs twice. Changing the sign attached to any homogeneous column therefore preserves the comparison. Given a saved table, evaluate the original nine comparisons on the putative points permuted by $p^{-1}$. The stored witness gives precisely the forbidden signs. The direct verifier also performs these nine checks for each table. This argument requires no existence claim about a new affine chart.

## A concrete additional clause

Number increasing triples from 1 in lexicographic order. A positive literal means the corresponding triple is counterclockwise. In a valid table the following eight signed literals cannot hold together:

```text
-20  -21  25  -39  41  53  -59  -65
```

They are the negative signs on triples 046, 047, 138, 256 and 345 and the positive signs on 058, 146 and 237. The corresponding DIMACS clause negates all eight literals. It excludes four packet-compatible tables missed by the previous clauses. One representative is line 5,697 of [tables.txt](tables.txt). Its new-to-original permutation is $(3,1,4,5,2,6,7,0,8)$ and its flip mask is zero. [All short clauses and their proof permutations](orbit-clauses.json)

## Independent coverage and proof replay

Each new clause was discovered by minimizing an unsatisfiable set of assumptions against the four-packet clauses and one relabeled geometric obstruction. A greedy selection covered the target orbit. Of the 4,462 selected clauses, 1,229 have eight literals, 2,291 have nine, and 942 have ten. Each has its own CaDiCaL proof, replayed with Marijn Heule’s LRAT checker. The archive includes all traces and their individual input and proof hashes. This is a verified cover; optimality of its size is open. [LRAT proofs](proofs.jsonl.gz) · [Discovery and formula builder](rules.py)

An independent C++ check enumerates all packet-compatible completions of each short conjunction, without SAT software or the product constraints. It propagates the possible signs in every quadruple, then branches both ways on a remaining free triple. Across all 4,466 old and new clauses it visits 14,704 recursive nodes. The union of the full tables found is exactly the enumerated orbit, and no selected clause captures more than four of those tables. A separate projected SAT enumeration gives the same count. [Completion checker](packet_cover.cpp) · [Coverage receipt](packet-cover.log) · [SAT enumeration](union-summary.json)

From this directory, Python 3.11 or later and a C++17 compiler suffice for the complete orbit and packet-coverage replay. The second command additionally rechecks all archived LRAT traces. Our tested checker was built with `cc -std=c99 -DLONGTYPE -O2 lrat-check.c -o lrat-check`. [Checker source](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c)

```sh
python3 replay.py
python3 replay.py --lrat-check /path/to/lrat-check
```

To rediscover the cover separately, run `python3 rules.py --discover --rules /tmp/rediscovered-rules.json` with python-sat 1.9.dev25 and its CaDiCaL 1.9.5 backend. The discovery search uses seed 107. The archived traces were generated with the CaDiCaL 2.1.2 executable.

For a 33-label encoding with the previous four exclusions already applied, the following command adds the first 20 new clauses at 52 increasing arithmetic progressions of **label indices**. The horizontal gaps of hypothetical points remain arbitrary. The prefix covers 80 additional nine-label tables and adds 1,040 clauses with no new variables. The full family would add 232,024 clauses on those embeddings. These figures measure coverage and formula size. The effect on solving Erdős #107 requires a separate end-to-end test.

```sh
python3 emit.py previous-filtered.cnf prefix-20.cnf --size 33 --limit 20
```
