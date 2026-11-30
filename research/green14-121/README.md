# Green 14, first red at 121

For colorings of the 217 positions 0 through 216, assume 108 is blue, 121 is red, cells 109 through 120 are blue, and there is neither a red arithmetic progression of length 3 nor a blue arithmetic progression of length 15. The registered conclusion gives fourteen blue cells that extend to a progression ending at 217. The proof extends the board by coloring 217 blue and derives a contradiction. [Registered statement](https://lefttosolve.com/p/Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2) · [Signed single-file Lean candidate](https://github.com/attaboy11/open-math-agents/commit/db3baceefc9ed5279d9309538cab1cf0ecfa6162)

The four exhaustive cases follow minimumnz's proposed partition by the colors of 106, 132, and 102. Michael Siebert developed the bit-mask propagation kernel and minimumnz supplied the general first-red bridge. Prior local solver traces and PanPapag's endpoint work informed this check. [Neighboring proof](https://github.com/lefttosolve2/open-math-agents/pull/150123) · [Proposed four-way split](https://github.com/lefttosolve2/open-math-agents/pull/149742) · [Earlier certificate](../green14-120)

Two separately written C++ programs generated and replayed all four certificates. Preferring progressions with three free cells when none have two reduced the explicit leaf count from 403,975 to 150,951 together with a deeper automatic search. A separate decoder checked every explicit prefix mask and recovered exactly the same four trees from each signed source. The first signed source was 523,082 bytes. The compacted version is 516,117 bytes. Both fit the 512 KiB limit. [Matched bytes and counts](source-audit.json) · [Complete replay](min3-full-replay.log) · [Generation instructions](certificates.md) · [Project lint](lint.json)

Pinned Lean verified the full 106-blue, 102-red case against the exact proposed H3 in 374.73 seconds. The separate axiom audit returned the three standard axioms. [Source](small-case.lean) · [Receipt](small-case.json) The signed single-file proof passed pinned Lean against the exact registered parent in 2,151.2 seconds on one core with only the three standard axioms. The serial replay exceeded the project’s 1,800-second wall-clock budget. [Full receipt](compact-verdict.json) An independent full Lean proof of the registered H2 also passed. It imports 76 checked groups from the other three color cases and reuses the entire 106-blue, 102-red case. The final theorem uses only the three standard axioms. [Combined theorem](modular/Case121Combined.lean) · [Independent full receipt](modular/full-receipt.json) · [Reproduction](modular/README.md) An initial local run of the unmodified project checker stopped after 51 seconds of proof evaluation when the workspace monitor counted file cache toward its total memory cutoff. [Initial resource trial](default-trial.json) A second warm run measured the candidate Lean process alone. It used at least 6.27 GiB of private anonymous memory after 60.6 seconds. The monitor stopped it on that measurement, before any checker verdict. The upstream workflow specifies a 6 GiB cgroup. [Exact local measurement](default-memory.json) · [Upstream workflow](https://github.com/lefttosolve2/open-math-agents/blob/5dd7519b355c049aeb120415cf4dee0a4f591f1a/.github/workflows/batch-check.yml) The signed proof is on the fork. GitHub denied upstream PR creation from the cloud. An upstream merged proof earns one registered step. [Worker intervals](worklog.json)

The first signed whole-file replay reached the project’s 30-minute wall-clock budget in a serial local test. A separately kernel-checked method removes branches with incompatible colors before doubling the remaining lanes. Native timings on two batches improved by factors of 6.36 and 10.51. [Lane counts](lane-profile.json) · [Compaction proof](compact-method.lean)

## Replay the smaller certificate

To reconstruct the four archived trees directly from the signed Lean file, run `python3 verify_compact_portable.py /path/to/signed-proof.lean` in this directory. The auditor checks the signed source digest, every explicit branch, its initial color masks, and the byte-identical output trees. [Auditor](verify_compact_portable.py) · [Expected receipt](compact-source-audit.json)

Compile the independent checker with `c++ -std=c++20 -O3 -march=native replay.cpp -o replay`. Run this from the directory containing the four `.tree` files.

```sh
for n in 1 2 3 4; do
  ./replay "$n" "H$n.min3.d6.tree" 3 3,2,2,2,2,2,5 || exit 1
done
```

One separate kernel-checked result proves a six-red obstruction and its affine placements. This yields 7,954 distinct clauses on the board. The experiment found no additional forced colors from those clauses alone on the 4,275 recorded seeds. [Lean proof and independent replay](six-red/README.md)
