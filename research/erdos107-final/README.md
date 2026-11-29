# The exact minimum is one convex heptagon for each of 16 backgrounds

A counterexample to Erdős #107 at n = 7 would consist of 33 points in the real plane, no three on a line, with **zero** seven-point subsets in convex position. We constructed sixteen 32-point configurations with no convex seven and tested every possible position for a 33rd point in the same affine plane. For every configuration the minimum is **exactly one**. The full conjecture and the $100 disproof prize remain open. [Problem and prize](https://www.erdosproblems.com/107) · [Left to Solve discussion, notes #517268 and #517860](https://lefttosolve.com/p/Erdos107.erdos_107)

## An example with small integer coordinates

Use the first configuration in the table of heights, with point i at horizontal coordinate i for i from 0 to 31. Add **(10, 156)** as point 32, one unit above the existing point (10, 155). The only convex seven consists of points **10, 11, 12, 13, 14, 15 and 32**. A direct convex-hull calculation checked all 4,272,048 seven-point subsets and verified that none of the 5,456 triples are collinear. [Exact coordinates](near/integer.json) · [Direct check](near/integer-direct-receipt.json) · [Height tables](seeds.json)

## Which arrangements were tested?

We drew eight recursive left/right constructions that keep every convex subset at size six or below. Each leaf is one point. At a join, the right block is translated vertically far enough that all mixed triples with two points on the left have one orientation and all mixed triples with two on the right have its opposite. Reflecting the vertical coordinate gives the other choice of signs. For a high right block, a convex polygon meeting both blocks has at most the longest lower chain on the left plus the longest upper chain on the right. The construction tracks both chain lengths, reverses their roles for a low right block and checks both children. Each completed seed was then independently checked by direct orientation tests. [Generator](build_seeds.py) · [Coordinate tables](seeds.json)

From each tree we produced a second configuration by changing individual heights across lines through pairs of other points. Each accepted move preserved general position and the absence of a convex seven. The output configurations differ in 81 to 717 labeled triple orientations from their tree inputs. [Mutation code](mutate.cpp) · [Second set of eight coordinate tables](mutations.json)

Twelve of the sixteen backgrounds have counts of convex fours, fives and sixes differing from all 42 heptagon-free deletion/chart combinations of the earlier examples by @nobugchaos and @peimanbb-dotcom. These twelve give eleven distinct count triples. For the other four, the counts match an earlier background and do not determine whether the arrangements are equivalent. [Original chart comparisons](review/all-charts.json) · [Mutated chart comparisons](review/mutated-all-charts.json) · [Earlier examples](../erdos107-heptagon/README.md)

## How we checked every possible insertion

The 496 lines through pairs of old points partition the plane into open regions. Along any one region all triple orientations stay fixed, so the convex polygons stay fixed as well. Points on the lines violate general position. The primary checker swept the intervals between intersections along every line and tested both sides, including unbounded intervals. It made 6,943,920 checks across sixteen arrangements, with repeated visits to some regions. A separate program enumerated the regions around intersections and reached the same lower bound. [Sweep and replays](insertion/README.md) · [Independent enumeration](review/fixed_chart.cpp)

We also counted all the heptagons across every region. A new point forms a convex seven with a particular old convex hexagon exactly when it lies strictly outside precisely one of the hexagon’s six supporting edge half-planes. Along a fixed line, the visible side of each edge can change only once. We added the intervals where each hexagon contributes one witness and kept the lowest total, testing both open sides of the line. A third search constructed explicit insertions achieving one. Two independent direct checks found exactly one seven in all 16 examples, including a four-point test that examined all 68,352,768 seven-point subsets across the examples. [Direct verification](min-review/explicit-minima.json) [Minimum for each background with attaining rational coordinates](minimum/results.json) · [Counting code](minimum/count.cpp) · [Explicit local constructions](near/split-receipt.json)

## Replay

Python 3, a C++17 compiler, and GMP with its C++ headers suffice. From this directory, use the following commands for the full-plane counts.

```sh
c++ -std=c++17 -O3 minimum/count.cpp -lgmpxx -lgmp -o minimum/count
python3 minimum/run.py
python3 insertion/replay.py --seeds seeds.json --output /tmp/107-tree-replay.json
diff insertion/seeds-receipt.json /tmp/107-tree-replay.json
python3 insertion/replay.py --seeds mutations.json --output /tmp/107-mutation-replay.json
diff insertion/mutations-receipt.json /tmp/107-mutation-replay.json
```

Each of the two input JSON files fixes the 32 heights for each named background. Results apply to those exact coordinates and to arbitrary insertions in their original affine chart. [Integer example and a full interval of attaining placements](near/README.md) · [Work log](worklog.json)
