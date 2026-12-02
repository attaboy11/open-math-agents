# Erdős 107, a 16-position cup-cap case

This certificate proves that the exact packet and central-sign assumptions of the registered H3 force at least one of its four ordered cup-cap patterns. The statement concerns Boolean colors on triples of sixteen ordered labels. It is a finite subproblem of the Erdős–Szekeres convex polygon conjecture. The $500 listed on the parent applies to the full problem.

The SAT calculation encodes the assumption that none of the four patterns occurs. Each retained input clause follows from a packet, a sign assumption, or the exclusion of a particular witness. A reverse unit propagation trace derives the empty clause. The independent verifier checks the geometric origin of every input clause, verifies it against the DIMACS file, and replays every inference including the final contradiction. The trace uses 6,922 input clauses and 6,736 derived clauses.

Download certificate.zip and audit.py into one directory. Run the following commands with Python 3, with its default assertion checks enabled.

```sh
python3 -m zipfile -e certificate.zip proof-data
python3 audit.py proof-data/recordcore27
```

The expected output, including SHA-256 digests for all three uncompressed files, is in replay.json. The verifier requires only the Python standard library.

The Lean checker for this family builds on i-kacba’s previously merged checker and AlexZander-666’s adaptation to a sibling. The H3 assumptions, independent SAT search, and trace here are specific to this leaf. The native project Lean verdict and upstream credit are tracked separately in the research ledger.

[Registered H3](https://lefttosolve.com/p/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3) · [Merged verifier by i-kacba](https://github.com/lefttosolve2/open-math-agents/pull/106479) · [Sibling proof by AlexZander-666](https://github.com/lefttosolve2/open-math-agents/pull/182852) · [Parent problem](https://www.erdosproblems.com/107)
