# The first move of the largest disk in clockwise Tower of Hanoi

Arrange four pegs clockwise. A move takes a top disk to the next peg and may only put it on an empty peg or a larger disk. Write D(u) for the shortest distance from a stack on peg 0 to a configuration u of n disks. Consider moving an entire tower of n+1 disks from peg 0 to peg 1. When the largest disk first moves, all n smaller disks must occupy pegs 2 and 3. Call that arrangement u. Reflecting the board by p ↦ 1−p modulo 4 interchanges these two pegs. Write R(u) for the reflected arrangement.

The exact minimum equals

$$1+\min_{u\in\{2,3\}^n}\big(D(u)+D(R(u))\big).$$

The Lean theorem states the equivalent test for every move budget, so it also handles possible paths without choosing a shortest path. Given a successful path, keep the part before the first move of the largest disk. Project the rest onto the smaller disks, deleting later moves of the largest. Reverse and reflect that second path to start at peg 0 again. Conversely, join the two smaller-disk paths with one legal move of the largest disk. This proves both inequalities. [Exact theorem](Reflection.lean) · [First-move decomposition](Split.lean) · [Legal moves](NativeGate.lean) · [Registered one-peg model](One.lean)

For 13 disks there are 4,096 possible arrangements at the crossing. Forty attain the minimum. Read from smallest disk to largest of the twelve smaller disks, one is **232323223232**. Its two legs have minimum lengths 1,833 and 2,547, giving **4,381** moves in all. A direct breadth-first search on the larger board independently found the same minimum among all 67,108,864 positions. The first two indices covered by the conjectured one-peg recurrence are 12 and 13. Both match the search. [Crossing results](separator.csv) · [Direct search](bfs-through-13.csv)

The power-series theorem proves that the conjectured generating function is equivalent to the twelve initial coefficients and the recurrence at every index greater than eleven. Proving how the optimal crossing changes with disk count remains open. [Lean coefficient proof](Series.lean)

## Finite proof for three pegs clockwise

The signed candidate for H2 of the proposed A338089 reduction establishes exactly 75, 134, and 233 moves to peg 3 for 5, 6, and 7 disks. An explicit path gives each upper bound. To prove each lower bound, Lean checks a distance label for every encoded state and every legal move. The numerical search also gives 57, 98, 179 to peg 1 and 66, 120, 210 to peg 2 for those sizes. The H2 statement is by perturbedmuffin. [Signed H2 proof](https://github.com/attaboy11/open-math-agents/blob/2d1d8bd9b8eb29e8da4e1fcfb3918fc5c2412137/proofs/oeis-a338089.R1.H2.lean) · [Full project-checker result](a338089-h2-verdict.json) · [Parent PR](https://github.com/lefttosolve2/open-math-agents/pull/113894)

## Reproduction and sources

Run the following commands in this directory with Python 3 and a C++20 compiler. The first command independently checks the saved labels and paths for 5–7 disks. The two programs enumerate all directed moves with the smallest disk in the lowest base-four digit. The elapsed times vary by machine.

```sh
python3 certify.py
c++ -std=c++20 -O3 bfs.cpp -o /tmp/cyclic-hanoi-bfs
/tmp/cyclic-hanoi-bfs
c++ -std=c++20 -O3 separator.cpp -o /tmp/cyclic-hanoi-crossing
/tmp/cyclic-hanoi-crossing
```

For the theorem sources use the project's pinned Lean 4.33.1 and Mathlib. With both registered statement modules compiled into the Lean search path, compile One, NativeGate, Split, Reflection and Series in that order, placing each output module in the same search path. The original statement blobs are f9265c17cc16225514a40c47461724b8a2a056eb (A338024) and b7f7d0eb61760c55e470f74947c5e76e008f0853 (A338089). The two principal theorems use propext, Classical.choice and Quot.sound. [Replay receipt](replay.json)

Paul Zimmermann supplied the one-step recurrence, distance data and a base-four program. Stefano Spezia proposed the generating function. Martin Ehrenstein extended the enumeration. The exact finite distances below reproduce values already published in OEIS. The current contribution supplies explicit certificates, the machine-checked first-move theorem, and the coefficient equivalence. [A338024](https://oeis.org/A338024) · [A292764](https://oeis.org/A292764) · [A338089](https://oeis.org/A338089) · [Zimmermann's program](https://oeis.org/A292764/a292764.txt)
