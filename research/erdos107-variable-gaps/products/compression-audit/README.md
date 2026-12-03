# Independent verification of the four orientation clauses

The four clauses have lengths 8, 8, 9 and 9. For a fixed increasing order on nine labels, among all Boolean sign tables satisfying every four-label packet constraint, they collectively exclude exactly eight. Those eight satisfy all nine strict product conditions ruled out by the checked planar determinant theorem. This verifies the geometric soundness of the four clauses and the exact local coverage of this certificate. [Lean theorem](../lean/Ringel.lean) · [Independent receipt](receipt.json)

The standalone Python verifier reads the quartic inequalities directly from the source hash in the Lean receipt. For each four-label packet it tests the supplied clauses on all 16 assignments. For each quartic guard it tests all 16 sign assignments with each value of the auxiliary flag. It then verifies each ordered reverse-unit-propagation deduction from the actual DIMACS premises, including the final empty clauses for the four compressed clauses and the separate eight-signature enumeration. The verifier uses the Python standard library. [Verifier](check.py)

For 33 labels it reconstructs the one-based lexicographic triangle numbering, verifies the packet clauses needed on each arithmetic progression of length nine, and compares the entire appended clause set. All 208 clauses on the 52 progressions match. The 474,634 existing DIMACS clause lines were preserved byte-for-byte. A result for the full Erdős–Szekeres problem would require further work beyond this local implication.

From the parent products directory, run `python3 benchmark.py --prepare build` and `python3 compress.py --append build/baseline.cnf guarded.cnf` to generate the inputs. Then run the following inside this audit directory, passing the four-packet 33-point baseline DIMACS input. Its SHA-256 is `37190f8589721c7ba174d7d29e1fe51486c02d219bf2d12ce1f2987e79287ea4`. The script reads the proof and CNF inputs from the parent directory by default. Use `--products DIR` to point it at another copy.

```sh
python3 check.py --base ../build/baseline.cnf
python3 mutations.py --base ../build/baseline.cnf
```

Three corrupted copies are rejected: a missing empty clause, a reversed guard flag, and a reversed literal in the 33-point file. [Mutation controls](mutations.json)
