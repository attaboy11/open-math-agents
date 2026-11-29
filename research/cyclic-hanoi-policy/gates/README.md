# Which smaller-disk configurations minimize the adjacent transfer?

For each of **1 through 13 smaller disks**, an alternating assignment to pegs 2 and 3 minimizes the cost of transferring the full tower to peg 1. At 13 smaller disks, the alternating word `2323232323232` gives **3,052 + 1 + 4,381 = 7,434** moves. Forty of the 8,192 possible crossing configurations attain that minimum. The previously listed OEIS value for the full 14-disk tower is 7,434. [All 256 minimizing words across the tested sizes](minimizers.csv) · [OEIS values](https://oeis.org/A338024/b338024.txt)

A word lists the pegs of the smaller disks from smallest to largest immediately before the largest disk's first move from 0 to 1. Its first leg runs from the full smaller tower on 0 to this word. Its second leg has the same length as a forward path from 0 to the reflected word, obtained by interchanging 2 and 3. We computed both distances using directed breadth-first search. Adding one move for the largest disk gives the crossing cost. [Every gate and its two lengths](gate-costs.csv)

| Smaller disks | Full tower | Minimum cost | Minimizing gates | Gap to next cost |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 6 | 2 | All minimize |
| 2 | 3 | 15 | 2 | 4 |
| 3 | 4 | 28 | 2 | 4 |
| 4 | 5 | 57 | 6 | 4 |
| 5 | 6 | 98 | 8 | 8 |
| 6 | 7 | 179 | 12 | 4 |
| 7 | 8 | 304 | 24 | 4 |
| 8 | 9 | 521 | 24 | 4 |
| 9 | 10 | 894 | 20 | 4 |
| 10 | 11 | 1,519 | 44 | 4 |
| 11 | 12 | 2,576 | 32 | 4 |
| 12 | 13 | 4,381 | 40 | 4 |
| 13 | 14 | 7,434 | 40 | 4 |

## Testing fixed patterns on later sizes

We fixed the test before inspecting the complete minimizing sets. It considered a word made from up to three initial letters followed by a repeating block of one to six letters, read from either the small- or large-disk end. After removing equivalent descriptions and identifying words related by swapping pegs, 848 oriented descriptions remained. Fifteen minimized at every training size from 5 through 9. The shortest training winner had period `23` and no initial letters. It attained the exact minimum at all four test sizes from 10 through 13. Four oriented descriptions survived all four tests. Two are the alternating model read from opposite ends. The 14-disk OEIS value was already known, and example gates at sizes 10 through 12 had been observed before this test. The held-out comparison concerns the costs of these specific gate choices. [Test design](test-design.md) · [Every surviving training model and its test errors](fixed-models.csv)

## What prefixes and suffixes tell us

Across every tested size from 3 through 13, **deleting the two smallest disks from any minimizing gate gives a minimizer two sizes earlier**. This held for all 40 minimizers at size 13. Extending the 32 size-11 minimizers by all four possible two-letter prefixes produces just 128 candidates, and exactly 40 are optimal. For example, the optimal suffix `22322332323` extends to `2222322332323` with cost 7,438, four moves above optimal. Deleting one smallest disk preserved optimality for only 20 of the 40 size-13 minimizers. [All extension counts and gaps](extensions.csv)

At sizes 11, 12 and 13, the five **largest** disks alternate in every minimizing gate. At size 13 these five disks give only two suffixes, `23232` and `32323`, while the five smallest disks realize eight different prefixes. The six largest disks give four possible suffixes. The size-10 data includes two additional five-letter suffixes. [Exact prefix and suffix counts](prefix-suffix.csv)

## Replaying the calculation

1. Compile `enumerate.cpp` with `c++ -O3 -std=c++20 enumerate.cpp -o enumerate`.
2. Run `./enumerate > gate-costs.csv`, then `python3 analyze.py`. These write every gate cost, exact minimizer, prefix/suffix frequency, extension test and periodic-model result.
3. Compile `verify_holdout.cpp` with `c++ -O3 -std=c++17 verify_holdout.cpp -o verify-holdout` and run `./verify-holdout gate-costs.csv`. It independently enumerates moves disk by disk, traverses all 67,108,864 states at size 13 using successive breadth-first layers, and checks both leg lengths for all 8,192 gates.

On the test host the full enumeration took 2.50 seconds with a peak resident set of 394,828 KiB. The independent largest-board replay took 2.16 seconds with a peak of 133,120 KiB. [Primary computation](enumerate.cpp) · [Pattern analysis](analyze.py) · [Independent replay](verify_holdout.cpp) · [Measured replay](holdout-verification.json)

Paul Zimmermann entered A338024 and described the base-four encoding in his Sage program. Martin Ehrenstein supplied a later C++ breadth-first search. In §2 of his 1994 paper, Paul Stockmeyer explicitly observed for the two-step transfer that the smaller disks may occupy either free peg when the largest disk first moves. Our tables give reproducible finite tests of adjacent-transfer minimizers. Establishing optimality of the alternating gate or the two-smallest-disk rule for every disk count remains open. [OEIS and contributor credits](https://oeis.org/A338024) · [Zimmermann's encoding](https://oeis.org/A292764/a292764.txt) · [Ehrenstein's program](https://oeis.org/A338024/a338024.txt) · [Stockmeyer's paper](https://www.cs.wm.edu/~pkstoc/boca.pdf)
