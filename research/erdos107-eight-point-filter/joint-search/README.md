# Simultaneous moves outside certified heptagon backgrounds

Starting from the compact 33-point drawing, we generated 92,000 joint moves. Each proposal moved 6–13 distinct labels simultaneously relative to the current drawing and included at least one vertex of the original heptagon. Integer-coordinate perturbations varied both the horizontal gaps and heights. One phase targeted an edge of a current convex heptagon; the other refined configurations outside the previously excluded regions.

The proposals gave **89,069 distinct labeled orientation patterns in general position**. Five proposals contained a collinear triple and 2,926 repeated an orientation vector (including the seed). Of the 89,069, **78,122** destroyed the original seven-point witness. **76,866** also failed to match every tested restriction under the original labels, in either global orientation. The restrictions covered:

* All 528 pairs of removed source labels. A pattern matches such a core exactly when every changed triple intersects that pair.
* All seven archived 30-point cores, the 29-point core obtained by removing 10,13,20,32, and the 28-point core obtained by removing 0,10,13,20,32.
* The separately certified partial triple-sign lists of all seven single-label deletions from the compact drawing.

No counterexample occurred. The smallest number of convex heptagons observed among the 76,866 escaped patterns was **eight**. In the highlighted drawing, independent exhaustive extension of convex subsets gives 22,670 convex quadrilaterals, 30,598 pentagons, 12,945 hexagons, eight heptagons, and no convex eight. The original drawing still has the smaller count of one. The eight-heptagon drawing serves as an example outside the tested neighborhoods.

For this highlighted drawing, additional comparisons allow **arbitrary relabelings**. None of the 203 nontrivial 31-point source cores matches any of its 528 31-point subsets on the pair of counts of convex quadrilaterals and pentagons. The same tests exclude all seven 30-point cores, the indicated 29- and 28-point source cores, and the earlier 29-point walk-1 obstruction. The seven partial sign lists were tested here only in the original labeling and its global reversal. The other 76,865 escaped patterns received the original-label tests only.

The C++ scorer counts convex subsets by pairs of oppositely turning chains with common endpoints. It compares the complete 5,456-bit orientation vectors for equality. The independent Python verifier uses the convex-four-subset characterization and arbitrary-precision integers. The determinant checks apply to actual point coordinates. The bounded search leaves the unrestricted problem open.

## Replay

```sh
c++ -std=c++17 -O3 joint.cpp -o joint
./joint source.points masks.txt 92000 219702
python3 check.py best.points
python3 audit_core.py
python3 fingerprint.py
python3 unlabeled_deep.py
```

The final command uses NumPy. The other checks use Python's standard library. Labels start at zero; `masks.txt` gives zero-based lexicographic triple indices, with each row length first, and `masks.json` names the rows. The search uses a fixed standard C++ PRNG with the supplied seed and numerical annealing decisions. Independent verification of the saved coordinates uses only integer arithmetic. `manifest.json` lists the portable sources and results with SHA-256 digests.
