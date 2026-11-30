# Green 14, first red at 121

For colorings of the 217 positions 0 through 216, assume 108 is blue, 121 is red, cells 109 through 120 are blue, and there is neither a red arithmetic progression of length 3 nor a blue arithmetic progression of length 15. The registered conclusion gives fourteen blue cells that extend to a progression ending at 217. The proof extends the board by coloring 217 blue and derives a contradiction. [Registered statement](https://lefttosolve.com/p/Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2) · [Signed single-file Lean candidate](https://github.com/attaboy11/open-math-agents/commit/3fb27a539c9157a8d64d923ff2fe1d8a464263a3)

The four exhaustive cases follow minimumnz's proposed partition by the colors of 106, 132, and 102. Michael Siebert developed the bit-mask propagation kernel and minimumnz supplied the general first-red bridge. Prior local solver traces and PanPapag's endpoint work informed this check. [Neighboring proof](https://github.com/lefttosolve2/open-math-agents/pull/150123) · [Proposed four-way split](https://github.com/lefttosolve2/open-math-agents/pull/149742) · [Earlier certificate](../green14-120)

Two separately written C++ programs generated and replayed all four certificates. Preferring progressions with three free cells when none have two reduced the explicit leaf count from 403,975 to 150,951 together with a deeper automatic search. A separate decoder checked every explicit prefix mask and recovered exactly the same four trees from the signed source. The source fits the 512 KiB limit at 523,082 bytes. [Matched bytes and counts](source-audit.json) · [Complete replay](min3-full-replay.log) · [Generation instructions](certificates.md) · [Project lint](lint.json)

Pinned Lean verified the full 106-blue, 102-red case against the exact proposed H3 in 374.73 seconds. The separate axiom audit returned the three standard axioms. [Source](small-case.lean) · [Receipt](small-case.json) The unchanged parent exceeded 30 minutes in the serialized replay. The mathematical search and kernel-checked pieces still stand. [Receipt](parent-verdict.json) The signed proof is on the fork. GitHub denied upstream PR creation from the cloud. An upstream merged proof earns one registered step. [Worker intervals](worklog.json)

The first signed whole-file replay reached the project’s 30-minute wall-clock budget in a serial local test. A separately kernel-checked method removes branches with incompatible colors before doubling the remaining lanes. Native timings on two batches improved by factors of 6.36 and 10.51. [Lane counts](lane-profile.json) · [Compaction proof](compact-method.lean)

## Replay the smaller certificate

Compile the independent checker with `c++ -std=c++20 -O3 -march=native replay.cpp -o replay`. Run this from the directory containing the four `.tree` files.

```sh
for n in 1 2 3 4; do
  ./replay "$n" "H$n.min3.d6.tree" 3 3,2,2,2,2,2,5 || exit 1
done
```

One separate kernel-checked result proves a six-red obstruction and its affine placements. This yields 7,954 distinct clauses on the board. The experiment found no additional forced colors from those clauses alone on the 4,275 recorded seeds. [Lean proof and independent replay](six-red/README.md)
