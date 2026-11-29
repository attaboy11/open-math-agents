# A legal clockwise Hanoi route with the conjectured length

For four pegs in a directed cycle, write A(n) for the minimum number of moves needed to move n disks from peg 0 to peg 1. Write F(n) for the integer sequence with initial values 0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519 and, from n = 12 onward,

$$F(n)=F(n-1)+F(n-2)+F(n-3)-2F(n-5).$$

**For every disk count of at least eight, a legal transfer takes exactly F(n) moves.** It follows that A(n) ≤ F(n). The eight smaller values have already been certified exactly. The conjecture asks whether A(n) = F(n) for every n. A matching all-size lower bound remains open. The pinned Lean 4.33.1 project checker accepted the single-file construction against the exact H2 of the proposed reduction. Its axiom audit listed propext, Classical.choice and Quot.sound. [Signed H2 proof](https://github.com/attaboy11/open-math-agents/commit/b9d7543f2d8a34885d1dd92b30013e411169d82d) · [Full checker receipt](h2-verdict.json) · [Parent proposal](https://github.com/lefttosolve2/open-math-agents/pull/117962) · [Eight smaller cases](https://github.com/attaboy11/open-math-agents/commit/8b9b19fc70f2e5f8dc96babfcd72a6cfcdfb5eb9)

At 100 disks the construction uses 392,470,120,987,287,671,260,152 moves. The offline explorer lets you jump directly to any move on a board of up to 1,000 disks. It expands just the portion of the recursive route needed to answer the request. [Download the explorer](https://github.com/attaboy11/open-math-agents/raw/refs/heads/research/progress/research/cyclic-hanoi-policy/clockwise-hanoi.html) · [Viewer verification](drill/verified.json)

The route attains the exact minimum through 24 disks. At every larger size it uses less than 0.0027% more moves than the minimum, by combining Bousch’s inequality with four finite shortest-path computations. [Derivation and assumptions](NEAR-OPTIMAL.md) · [Reproduce the exact distances](exact-distances/README.md)

## Why 70 route types suffice

At the first move of the largest disk from peg 0 to peg 1, the smaller disks must be on pegs 2 and 3. Testing every crossing arrangement through 13 smaller disks suggested a particularly simple choice for the entire stack. Put the smaller disks on those pegs alternately in order of size. For a 14-disk tower, the two legs have lengths 3,052 and 4,381, joined by one move of the largest disk. Their sum is 7,434. [Complete finite crossing data](gates/README.md) · [Earlier first-move theorem](../cyclic-hanoi/README.md)

A path also needs to get to each crossing configuration. For these intermediate tasks the smallest disks can follow a repeating two-peg pattern while the largest five take specified positions. Starting from the transfer of the whole tower, the prescribed routes call only 34 types of smaller transfer on even boards and 36 on odd boards. Each rule gives the crossings of the largest disk, the positions of the others at those instants, and the routes on the board with one fewer disk. Peg rotations preserve legal paths. Reflecting the pegs and reversing time also preserves them. These two symmetries let many calls use the same rule. The base has 34 explicit eight-disk paths containing 3,624 elementary moves in total. [All 70 rules](policy.json) · [Base routes](base_paths.json)

A separate integer calculation proves that the root route has length F(n) for all n. Each rule adds the costs of its child routes to its number of crossings. The resulting cost vectors satisfy a fixed linear identity, first checked exactly at one size and then propagated by induction. The sequence F satisfies the same identity. The matching initial costs determine all later ones. This verifies the length independently of the numerical search that discovered the routes. [Arithmetic proof](ARITHMETIC.md) · [Lean length theorem](PolicyArithmetic.lean)

## Checking the construction

Run both commands from this directory with Python 3. The first checks legal base paths and the recursive geometric conditions. The second verifies the all-size arithmetic certificate using exact integers. The complete Lean source in the signed commit imports only the proposed parent reduction. The final native replay observed about 7.04 GiB peak process RSS. The upstream runner's memory cgroup was not reproduced. [Resource receipt](h2-resources.json)

```sh
python3 verify_routes.py
python3 verify_krylov.py policy.json --annihilator -4 4 3 -1 -3 1
```

The exact distance vectors suggest a next test for the lower bound. With 12 through 23 smaller disks, all 40 minimizing crossing words at each new size come from the previous set by inserting the complement of its fourth bit at position four, counting from the smallest disk. The equality was tested for all eleven transitions. A proof that the pattern persists at arbitrary sizes remains open. [Reproducible set comparison](exact-distances/gate_insertion.py)

The separate weighted-template result replaces a single smallest disk with a tower of k disks. A checked 14-disk route moves that disk 2,645 times and moves the others 4,973 times, giving A(k+13) ≤ 2,645 A(k) + 4,973 for every k. [Weighted certificate](weighted/Route14.lean)

## Sources and scope

Paul Zimmermann proposed the adjacent-transfer recurrence. Stefano Spezia supplied the generating function. Martin Ehrenstein extended the published adjacent-distance table from 16 to 21 disks. Sudharsan Rajendiran wrote the registered one-peg Lean statement. The contribution documented here is the constructive side of that registered problem. [OEIS A338024](https://oeis.org/A338024) · [Published distance table](https://oeis.org/A338024/b338024.txt) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/65608)

Paul Stockmeyer described the first-largest-disk constraint in his survey of four-peg variants. Daniel Berend and Amir Sapir studied constructive and asymptotic bounds for cyclic puzzles and the effect of minimizing smallest-disk moves. Thierry Bousch proved the exponential growth rate for perfect-tower transfers and a recurrence inequality for their minimum lengths. His result supplies the lower estimate used in the accompanying comparison. [Stockmeyer](https://www.cs.wm.edu/~pkstoc/boca.pdf) · [Berend and Sapir](https://doi.org/10.1145/1159892.1159893) · [Bousch, Corollary 5.6](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/rot_thc.pdf)
