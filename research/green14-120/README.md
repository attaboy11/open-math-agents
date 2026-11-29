# Green 14, first-red positions 120 through 122

This is H4 of merged reduction #77893. The registered finite step asks for a terminal progression in a two-coloring of 217 positions. Its hypotheses forbid red three-term progressions and blue fifteen-term progressions. Extending the board with a blue final position translates a counterexample into a coloring of 218 positions with both prohibitions. The Lean bridge proves that unsatisfiability of the three explicit Boolean formulas implies the exact registered step. The completed checks below used external certificate verification. A full Lean check of the unsatisfiability certificates remains open. PanPapag separately reported a stronger result for position 122 on the unextended board. [Registered target and team note #460153](https://lefttosolve.com/p/Green14.W_3_15.R1.H2.R1.H4.R1.H4) · [Merged reduction #77893](https://github.com/lefttosolve2/open-math-agents/pull/77893)

| First red position | Independent C++ search states | LRAT-verified clauses | SHA-256 of input CNF |
| --- | ---: | ---: | --- |
| 120 | 24,815,549 | 6,753,119 | `9866e5b4d8d445a26fd4af59624ec35045615385d8a7f2c93d615f69f4a46f95` |
| 121 | 18,121,601 | 3,167,616 | `22ba841dd5c97f3e99559088ea94bd2aa821ec816585645d3fe6e7ba1f03e495` |
| 122 | 4,495,072 | 1,424,019 | `3a3426e84d3617d0a4fb7d3cebf807feb366c6e2293267a8fbdc9c2680591902` |

The Python generator and Lean exporter produced byte-identical DIMACS files. The independent C++ bitset search exhausted each finite search tree, and CaDiCaL 2.1.2 returned UNSAT in all three cases. LRAT-TRIM checked each certificate against its own input formula. Verification exits with status 20 and prints `s VERIFIED`. CaDiCaL's expected UNSAT exit status is also 20. The multi-gigabyte LRAT files can be regenerated locally.

## Reproduce the finite results

Use a C++20 compiler, Python 3, CaDiCaL 2.1.2, and [LRAT-TRIM at the checked revision](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12).

```sh
python3 sat.py
c++ -O3 -std=c++20 scout.cpp -o scout
for p in 120 121 122; do
  ./scout "$p" 1000000000
  cadical --lrat --no-binary "case$p.cnf" "case$p.lrat"
  lrat-trim --rup "case$p.cnf" "case$p.lrat"
done
```

Under the registry's pinned Lean 4.33.1 and Mathlib, compile Target, Bridge and InputCNF in that order with the bridge directory on LEAN_PATH. InputLRAT expresses the result conditional on accepted Lean LRAT checks. Export emits the three DIMACS files. Target uses the exact registered proposition with a narrow Mathlib import.
