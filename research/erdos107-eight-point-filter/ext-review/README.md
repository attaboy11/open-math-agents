# Seven 32-point configurations that force a heptagon after extension

The compact 33-point drawing in `compact.points` has just one convex heptagon, on its zero-based labels 10, 11, 12, 13, 14, 15 and 32. Delete any one of those seven. **Every general-position 33-point set containing a realization of the remaining 32-point order type has seven points in convex position.** The old points may all move together or independently as long as their triple orientations are preserved. The new point may be anywhere. Reflecting all orientations preserves the conclusion. Reinstating the deleted point gives a drawing achieving exactly one heptagon for every case.

| Deleted label | Convex hexagons on the remaining 32 points | Sufficient old triple signs (out of 4,960) |
|---:|---:|---:|
| 10 | 13,196 | 4,370 |
| 11 | 12,750 | 4,063 |
| 12 | 10,408 | 4,295 |
| 13 | 10,227 | 4,175 |
| 14 | 10,633 | 4,184 |
| 15 | 10,756 | 4,348 |
| 32 | 10,413 | 4,272 |

The distinct hexagon counts distinguish the seven backgrounds even after relabeling and reflection. The signs listed in each certificate suffice on their own if the unlisted triples are in general position.

## How the certificate works

For every old pair a,b, introduce a Boolean recording the orientation of the triangle formed by a,b and the new point. At each old pivot, fold all rays through the other points into a half-turn about the ray through an anchor. The signs against the new point have at most one transition along that half-turn. In addition, the three oriented areas made by the new point and the edges of an old triangle sum to the area of that triangle. These two facts restrict realizable Boolean assignments. They use only old triple orientations.

For each old convex hexagon, forbid a sign assignment placing the new point to the right of exactly one of its counterclockwise edges and to the left of its other five. Such a placement retains all six old vertices and adds the new point as a seventh vertex. The Boolean formula is unsatisfiable in every case. A separate geometry checker reconstructs the premises used by each compact proof, and an LRAT checker verifies the Boolean refutation. `single-certificates.zip` contains the stated partial orientation lists, their geometric reasons, the seven compact formulas and their traces. The mathematical derivation and executable audits are distinct from a full formalization of the geometry in Lean.

## Comparison with earlier certificates

The previous 29-point obstruction has 13,793 convex quadrilaterals and 19,470 convex pentagons. Among **all 40,920 subsets** of 29 points of this 33-point drawing, only five match its quadrilateral count. All five fail its pentagon count. No relabeling or reflection can embed the archived 29-point obstruction. Run `python3 compare.py` for the independent count.

The seven backgrounds also fail to satisfy every one of the sixteen earlier **partial** lists of 32-point orientations, even with arbitrary relabeling and global sign reversal. For any bijection carrying an old ordered pair (i,j) to (u,v), the number of new points on the positive side of uv must lie between the prescribed positive count of ij and 30 minus its prescribed negative count. For a proposed assignment i→u these bounds give a bipartite graph of possible assignments for all other labels. If a set of labels has fewer possible images than its size, Hall's condition rules out i→u. Repeated eliminations leave an old label with no possible image in each of the 224 comparisons. A Python checker verifies each of 19,820 Hall witnesses independently. It uses the archive’s original zero-based labels. [Previous archive](https://github.com/attaboy11/open-math-agents/tree/f3e9fb0d251d04b97ffe01d356d937e9a3ab981a/research/erdos107-order-type-extensions)

## Replay

```sh
python3 replay_single.py /path/to/lrat-check
python3 compare.py
python3 oldpartial/audit.py
```

The Hall checker requires NumPy. The two other replays use the Python standard library. `oldpartial/extract.py` reproduces the older partial-sign lists from the previous certificate ZIP with its SHA-256 checked. `coverage.json` records the size of each partial one-point certificate. These results exclude specific order types as 33-point counterexamples. The unrestricted problem remains open.
