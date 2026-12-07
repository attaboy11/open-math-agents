# Sixteen-point mirror case of Erdős 107

The full exact H3 of fastnormal1’s merged reduction #113147 passed pinned Lean 4.33.1 against its canonical parent chain in 639.86 seconds. Importing the compiled source confirmed the exact theorem type and the three standard axioms. The registered condition allows exactly two orientations on the six distinguished adjacent triples. Reflection exchanges them and preserves the conclusion, so a certificate for one orientation suffices. [Registered parent and author](https://github.com/lefttosolve2/open-math-agents/pull/113147).

An independent checker decoded the packed words and all learned rows directly from Canonical.lean, compared their meanings to the actual registered predicates, and replayed 107,391 literal single-pivot resolutions to the empty clause. Four of the six unit hypotheses occur in the trimmed derivation. For an independent run from this folder, use `python3 verify.py parent.lean Canonical.lean`. The witness definitions and general resolution framework credit i-kacba (#106479), AlexZander-666 (#182852), fastnormal1 and the earlier attaboy11 leaf proofs. See scope.md for the exact case.

This is a registered finite subproblem of Erdős 107. The proof concerns 16 Boolean-labeled vertices with prescribed hypotheses. Solving the unrestricted Erdős–Szekeres conjecture would require more. Upstream submission and merge credit are tracked separately in the progress ledger.

The signed two-file fork contains the exact accepted source. Both upstream PR transports returned 403, and no PR existed for that head on recheck at 12:47 UTC. Desk handback was confirmed in note #1738271. [Signed batch](https://github.com/attaboy11/open-math-agents/commit/f535d421d1aa863c4ac95967c311897cfd040004).
