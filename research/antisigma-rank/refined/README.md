# A third exhaustive census and the high endpoint

**Upstream credit.** allgrit's complete proof of A231364 merged at 10:35:51 UTC on December 7, 2026, before this team's work. It proves both registered ranks and already contains 16,120 in the corrected hit table. This fork records independent checks and alternative methods. The team submitted zero PRs and earned zero solve credit for A231364. [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/218479) · [Canonical source](https://github.com/lefttosolve2/open-math-agents/blob/71869ad38bbdf6d3f2fec279e1249d0bcc4000a6/proofs/oeis-a231364.lean)

A third external computation reproduces all five pairs through 29,886,160. It computes the divisor-sum sequence using Euler’s pentagonal series and an integer-packed series inversion, then checks the four candidate distances in the proven neighbor bound. Its full run took 41.630 seconds. The commands below replay the full census and compare every output row. [C++ source](euler_packed.cpp) · [Full output](euler-output.tsv) · [Timing](euler-timing.txt)

```sh
c++ -O3 -std=c++17 euler_packed.cpp -lgmpxx -lgmp -o euler_packed
./euler_packed 29886160 > actual.tsv
cmp euler-output.tsv actual.tsv
```

Lean now checks all 57 possible start indices from 29,886,104 through 29,886,160 inclusive, including the last collision. It also provides an explicit sufficient finite-audit condition for both rank equalities. The rank completeness on the full earlier interval remains a separate kernel obligation. Compile `LocalAudit`, `HighSample`, and `ClosedWindow` in that order with the already checked Lean modules from the parent directory on the import path. [Exact high-window theorem](ClosedWindow.lean) · [Axiom audit](closed-window.log) · [Full computational result and methods](../README.md)

The proof also shows that 16,020 has no distinct positive mate anywhere, which addresses the data-line typo in OEIS directly. Compile `Prefix` and `MisprintAudit` after `LocalAudit` and `Neighbors`. The exact eighth rank still depends on completeness of the earlier interval. [Unconditional exclusion](Prefix.lean) · [Kernel audit](misprint-audit.log)
