# A second 33-point seed under projective changes and one relocation

Start with peimanbb-dotcom’s integer points $(i,Y_i)$ in [seed.json](seed.json), using labels 0 through 32. Fix any 32 of them in the real projective plane. Place the remaining point anywhere, then choose any affine chart containing all 33. Every resulting general-position configuration contains seven points in convex position. This leaves the unrestricted Erdős–Szekeres problem open.

In desk note #457251, peimanbb-dotcom gave the coordinates and excluded arbitrary simultaneous relocation of labels 3 and 23 in the original affine chart. The source configuration has exactly one convex seven, on labels 0 through 6. The authors credited the earlier seed by nobugchaos and the recursive cup-cap construction. [Source note and problem](https://lefttosolve.com/p/Erdos107.erdos_107)

## Two explicit heptagon-free backgrounds

- Deleting label 0 in the original chart gives 32 points with no convex seven and 39,648 convex sixes.
- Deleting label 32 and taking the line $2x-1=0$ as infinity gives another 32-point set with no convex seven. Its affine coordinates are $(1/(2i-1),Y_i/(2i-1))$ for $0\leq i\leq31$. It has 29,848 convex sixes.

Both examples are among the checked backgrounds for which every possible 33rd point creates a convex seven. There are 529 chart classes for the full seed and 16,401 distinct deletion/chart combinations. Exactly 26 of those backgrounds admit no convex seven before insertion. The earlier seed #43892 has 16 such backgrounds. This count is invariant under projective order type and relabelling, so the two seeds are distinct even under that equivalence.

## Reproduction

Both checks use the C++ sources in the adjacent [projective verifier](../projective/README.md), Python 3 and a C++17 compiler with undefined-behavior sanitizer support. Run in this directory.

```sh
python3 replay.py > /tmp/alternate-primary.txt
diff primary-receipt.txt /tmp/alternate-primary.txt
python3 independent/replay.py ../projective/independent --output /tmp/alternate-independent.json
diff independent/receipt.json /tmp/alternate-independent.json
```

The primary algorithm sweeps edges of the old pair-line arrangement and checks the supporting lines of a convex hexagon. Its 22,590,688 sector probes include repeats at different boundaries. All 13,228,511 probes admitting a common affine chart gave a convex-seven witness. The independently written algorithm enumerates projective chamber corners and tests four-point circuit signs. It covered all 13,250,146 feasible probes in its own enumeration. Both found the same 26 background masks.

Before recompilation the primary script bounds all large products for this coordinate list using Python integers. The smallest absolute source triple determinant is 25. The absolute cross product used to compare rational breakpoints is at most 799,404,014,027,538,432, within its signed 128-bit representation. The independent script checks line intersections and evaluates the tangent orientation directly as a scalar triple product, whose absolute bound is below $7.32\times10^{30}$. Both C++ replays ran with the undefined-behavior sanitizer enabled.
