# Replaying the unrestricted upper bounds on the 34- and 36-squares

The ordinary square admits at most 228 V-pentominoes at side 34 and 256 at side 36. These are earlier computer-assisted results. On December 2, 2026, wzwzwz9394 posted packings attaining the bounds in project note 974154, and Kimdoyeon9 reported the unrestricted upper bounds in note 997729. We replayed the finite cases for these two sides from lania980’s subsequent release. Our separate Lean files check our tile coordinates and optimality among half-turn-symmetric packings. [Project notes](https://lefttosolve.com/api/desk/board?problem=oeis-a214294) · [Fixed computational proof](https://gist.github.com/lania980/5d7f0c854a4a585601c2e650139cd072/8d97b0a90ad3ee2b2d66776a613508d090fcb2b9)

| Side | Hole-budget classes up to square symmetry | Eliminated by edge constraints | Checked LRAT refutations | Checked clause additions |
| ---: | ---: | ---: | ---: | ---: |
| 34 | 31 | 15 | 16 | 239,611 |
| 36 | 31 | 13 | 18 | 668,344 |

The search asks whether an unrestricted packing can leave eleven holes. Removing tiles from any packing that improves on the displayed maximum would give exactly eleven holes. Square symmetries reduce the list of hole budgets. The tiles in a candidate packing may have arbitrary orientations and positions. The release computes edge compatibility and generates a complete finite SAT instance for each surviving budget. On this replay, CaDiCaL 2.1.2 reproduced all 34 CNF digests and all 34 LRAT proof digests. The release’s separate checker verified every generated proof. The saved report also records the 28 cases resolved by edge constraints. [Replay receipt](unrestricted-34-36-receipt.json)

## Reproduction

Use Git, Python 3.11 or newer, Node.js and CaDiCaL 2.1.2 with text LRAT support. Run in a new working directory. The downloaded release includes the finite instance generator, the edge computation and the proof checker.

```sh
git clone https://gist.github.com/5d7f0c854a4a585601c2e650139cd072.git upper-source
cd upper-source
git checkout --detach 8d97b0a90ad3ee2b2d66776a613508d090fcb2b9
python3 -B unpack.py
cd finite
python3 -B replay_finite.py --solver "$(command -v cadical)" --n 34 36 \
  --workers 2 --seconds 90 --work "$PWD/replay-work"
```

The tested run took 67 seconds. The generated `finite-replay-report.json` has SHA-256 `6f81aad9582a6add9dcf31641c21ecd621b99af8b790c262aec07d19a485b23f`. The source location and thread count can differ. To check the mathematical outcomes with another compatible solver build, compare the side, budget, status and CNF digest for every class, and verify the newly generated LRAT traces. [Source instructions](https://gist.github.com/lania980/5d7f0c854a4a585601c2e650139cd072/8d97b0a90ad3ee2b2d66776a613508d090fcb2b9#file-00-readme-md)

Our witnesses and the December 2 witnesses give two distinct optimal layouts up to rotation and reflection on each board. On the 34-square, our layout leaves all four board-corner cells vacant and the earlier layout covers all four. The roles reverse on the 36-square. To verify all tiles and compare the eight possible symmetries, run `python3 compare_packings.py`. [Comparison results](packing-comparison.json) · [Earlier coordinates](wzwzwz9394-note-974154.json)
