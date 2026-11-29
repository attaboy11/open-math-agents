# A universal upper bound for an adjacent peg transfer

Let a(k) be the minimum number of legal moves needed to move k disks from peg 0 to peg 1 on the directed four-peg Tower of Hanoi. For every natural k the checked bound is

```text
a(k + 13) ≤ 2645 · a(k) + 4973.
```

A specific 14-disk route reaches peg 1 in 7,618 legal moves. Its smallest disk moves 2,645 times, and the remaining disks move 4,973 times. Replace each move of the smallest disk by one complete transfer of a k-disk tower between adjacent pegs. The other 13 disks follow their original moves. The substitution theorem verifies this replacement against the registered legality and path definitions, including k = 0. The result is an upper bound for every k. The registered exact recurrence remains open. [Template and bound](Route14.lean) · [Route checker](../hanoi-lift/Route.lean) · [Substitution theorem](../hanoi-lift/Substitution.lean)

The source route is the row with disks = 14 and destination = 1. Hexadecimal digits 0 through D indicate disks from smallest to largest. Running `python3 weighted_bound.py` checks every move in Python, reconstructs each state, and emits the 159 short Lean certificates. The selected ASCII move string has SHA-256 `9c29e4b7a7a5f13ce2828b21ea4d9785f30dd6a1954450d3e77158d4629cfc22`. [Input moves](moves14.csv) · [Python replay and generator](weighted_bound.py) · [Replay result](route-replay.json)

The single-file route certificate compiled under Lean 4.33.1 in 56.94 seconds. The kernel reported only `propext`, `Classical.choice` and `Quot.sound`. A second replay compiled the same chunks in 14 smaller modules and checked their composition. [Single-file audit](route14-verified.json) · [Modular audit](bound-verified.json)
