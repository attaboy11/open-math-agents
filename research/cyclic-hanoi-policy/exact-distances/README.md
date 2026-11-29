# Exact clockwise Hanoi distances for 22 through 24 disks

With four pegs in a directed cycle, the shortest path moves a full 22-disk tower to the next peg in **508,338 moves**. The corresponding distances at 23 and 24 disks are **861,971** and **1,461,580**. The calculation starts from the move rule and uses integer shortest-path arithmetic throughout.

| Disks | One peg clockwise, A338024 | Two pegs clockwise, A292764 | Three pegs clockwise, A338089 |
| ---: | ---: | ---: | ---: |
| 21 | 299,797 | 353,210 | 390,775 |
| 22 | 508,338 | 598,916 | 662,610 |
| 23 | 861,971 | 1,015,542 | 1,123,545 |
| 24 | 1,461,580 | 1,721,976 | 1,905,112 |

On 29 November 2026 the three OEIS b-files ended at 21 disks. OEIS credits Martin Ehrenstein with the adjacent-transfer computations for sizes 17 through 21. Sequence Machine also displays the higher adjacent values as coefficients of the conjectured generating function. The calculations here provide finite shortest-path verification beyond the OEIS tables. Zimmermann’s proposed recurrence for every tower size remains open. [Adjacent b-file](https://oeis.org/A338024/b338024.txt) · [Opposite b-file](https://oeis.org/A292764/b292764.txt) · [Three-step b-file](https://oeis.org/A338089/b338089.txt) · [Sequence Machine formulas](https://sequencedb.net/s/A338024)

## Reproduce

On 64-bit little-endian Linux with a C++20 compiler and Python 3.11 or later, run the following command from this directory. It builds a 20-disk matrix checkpoint locally, then checks the three distances at 21 through 24 disks using forward rows and independently implemented backward columns. The run takes several minutes. The optional `--out DIRECTORY` retains the intermediate checkpoint and per-gate distance vectors.

```sh
python3 replay.py
```

A shorter run checks the 22-disk result. Adding `--raw16` also verifies every one of the 4,294,967,296 ordinary configurations of 16 disks by a separate breadth-first search.

```sh
python3 replay.py --base 17 --disks 22
```

## How the calculation works

At each move of a larger disk, all smaller disks occupy the two pegs outside that move. We call their assignment to those pegs a *gate word*. The four directed distance matrices between types of gate obey an exact recurrence. It removes the largest disk, records its forced sequence of zero to three moves, and minimizes over the gate words where those moves occur. Removing a full lap of that disk preserves all smaller moves and shortens the path. This gives both directions of the recurrence. [Definitions and proof](ALGORITHM.md)

The matrix builder groups rows that differ only by an additive constant and does the same for columns. If the distance from word \(u\) to word \(v\) is stored as \(a_u+K_{s(u),t(v)}+b_v\), then composing two distances at a shared word \(v\) requires the minimum of \(b_v+a'_v\) for each pair of classes \((t(v),s'(v))\). This formula preserves every directed distance. Hashes select possible matching rows, and an exact entry-by-entry comparison decides equality. The number of classes observed at these sizes makes the calculation practical. [Integer matrix implementation](compressed.cpp)

At the upper levels the forward implementation applies the quadrant recurrence to vectors. For a tower with \(m+1\) disks, let \(x\) be the first row of \(P_2(m)\) and let \(y\) be \(x\) in reverse word order. For displacement \(d=1,2,3\), the exact distance is \(d+x\otimes P_1(m)^{\otimes(d-1)}\otimes y\), with matrix multiplication over the min-plus operations. The backward implementation instead propagates the column for a fixed full target tower and reads the distance directly at the starting corner. The programs share the move rule and lower-layer checkpoint. One propagates corner rows forward. The other computes three full-tower terminal columns backward. [Forward implementation](lift.cpp) · [Backward implementation](backward.cpp)

For 22 disks, the forward calculation evaluates all 2,097,152 assignments of the smaller 21 disks to pegs 2 and 3. Forty assignments attain the adjacent minimum. The word `232232323232323223232`, read from smallest to largest, gives shortest half-paths of 212,595 and 295,742 moves. The intervening move of the largest disk gives 508,338. All 8,388,608 gate distances used for the 24-disk adjacent result are covered by the same calculation. The full unsigned 32-bit little-endian vectors have recorded SHA-256 digests. [Forward results and digests](results.json) · [Independent backward receipts](backward-results.json)

The minimizing words obey one additional finite rule. From 12 through 23 small disks, each new set is obtained from the previous set by inserting a disk in fourth-smallest position and putting it on the peg opposite the old fourth-smallest disk within the pair {2, 3}. The check compares entire sets of 40 words at each of the 11 transitions. The rule has exceptions at the preceding 11-to-12 transition. The reproduction command checks the stated range using the exact distance vectors. [Insertion check](gate_insertion.py)

The Python reference search checks 6,200 ordinary configurations. The independent bitset breadth-first search at 16 disks reproduces the entire 65,536-entry gate vector byte for byte, with SHA-256 `c22aeb6ad1e10422c6cf1c6718dc513e148904db53dbab84d895c8155b446e78`. Paul Zimmermann and Martin Ehrenstein previously published base-four state-space algorithms. Stefano Spezia proposed the generating function for the adjacent transfer. [Small reference check](verify.py) · [Full graph verifier](raw_layers.cpp) · [Zimmermann’s program](https://oeis.org/A292764/a292764.txt) · [Ehrenstein’s program](https://oeis.org/A338024/a338024.txt)
