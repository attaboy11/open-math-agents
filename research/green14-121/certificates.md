# Certificates for the Green 14 first-red case at cell 121

The board has 218 cells numbered 0 through 217. A complete coloring violates at least one requirement when a red 3-term arithmetic progression or a blue 15-term arithmetic progression occurs. Each search starts with 121 red, with 108 through 120 and 217 blue, and with the additional assignments shown below.

| Case | Additional red | Additional blue | Standard leaves | Min-three, depth-six leaves |
|---|---|---|---:|---:|
| H1 | 106, 132 | — | 74,549 | 28,171 |
| H2 | 106 | 132 | 136,666 | 51,794 |
| H3 | 102 | 106 | 58,499 | 21,599 |
| H4 | — | 106, 102 | 134,261 | 49,387 |
| Total | | | 403,975 | 150,951 |

The two cases on 106 red exhaust the colors of 132. The cases on 106 blue do the same for 102. This gives an exhaustive split of the same common root.

## Producing and checking the data

A tree stores its cells in preorder, one byte per node. An internal byte between 0 and 217 requests a red child followed by a blue child. A byte of 255 terminates a branch and invokes a deterministic finite test. Standard tests propagate 3 rounds, then make three automatic splits followed respectively by 2, 2 and 5 rounds. Each propagation round first closes red pairs and then checks all 15-term progressions for forced red points. In a consistent branch the standard decision rule prefers the lowest free point from a 15-term progression containing exactly two free points and 13 blue points. Its fallback is the lowest free point anywhere.

The depth-six variation also considers a 15-term progression with exactly three free and twelve blue positions when there is no two-free progression. It begins with 3 propagation rounds and uses the subsequent round counts 2, 2, 2, 2, 2, 5. Every automatic split considers both colors, so the preference affects certificate efficiency only.

The following commands reproduce case 1 on a C++20 system. Replace both occurrences of 1 with another case number to reproduce that case.

```sh
c++ -std=c++20 -O3 -march=native search.cpp -o search
c++ -std=c++20 -O3 -march=native replay.cpp -o replay
./search 1 case1.tree 50000000
./replay 1 case1.tree
GREEN_AUTO_MAX=3 GREEN_SCHEDULE=3,2,2,2,2,2,5 ./search 1 case1-min3.tree 50000000
./replay 1 case1-min3.tree 3 3,2,2,2,2,2,5
python3 pack.py 1 case1.tree case1.json
```

The generator propagates one branch at a time and removes satisfied 15-term clauses. The replayer enumerates progressions independently, storing the colors of up to 64 branches per board cell. It reads each byte of the original tree and verifies every terminal branch under the specified schedule. The JSON packing encodes each internal node as the flag bit 1 plus eight position bits. A leaf has one zero bit. All bits are read least-significant first. A standard JSON leaf is compatible with the upstream `k` lemma. The min-three variation requires the separate matching generalized checker.

The reference for the compact collector, proof kernel and standard suffix schedule is the minimumnz submission for first red 122. Its source credits the parallel checker originally used by Michael Siebert. The present certificates use the four cases from the proposed reduction by minimumnz; this directory records finite checks, and each registry submission has its own Lean verdict. [Neighboring proof and source credits](https://github.com/lefttosolve2/open-math-agents/pull/150123) · [Four-case reduction](https://github.com/lefttosolve2/open-math-agents/pull/149742)
