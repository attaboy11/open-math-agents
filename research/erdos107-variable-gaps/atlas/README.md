# Two horizontal grids suffice for six labeled planar points

For six planar points in general position, label the points in strictly increasing order of horizontal coordinate. All twenty triangle orientations can be realized with integer heights on one of the following two horizontal grids.

| Grid | Horizontal coordinates | Number of realized sign patterns |
|---|---|---:|
| A | 0, 3, 4, 5, 8, 10 | 892 |
| B | 0, 4, 5, 6, 7, 15 | 892 |

There are 908 distinct realizable patterns, and 876 occur on both grids. The two endpoints can always be assigned height zero. The largest absolute interior height among the 908 supplied witnesses is 1,712. A single horizontal grid cannot cover all patterns. Even combining a grid with the horizontal reflection of that grid cannot cover all patterns. Thus two is the minimum number of grids, and the two-grid construction needs genuinely different horizontal spacings. The first open case of Erdős #107 concerns 33 points; the theorem here covers six. [Six-point Lean theorem](lean/SixPointAtlas.lean) · [Reflected-grid lower bound](lean/MirrorLower.lean) · [Integer witnesses](two.json)

## Checking that the list is complete

Use one bit per increasing triple in lexicographic order; bit 0 is the triple 012. A one means positive signed area. On every increasing four-label subset the four triangle signs in lexicographic order change at most once. This necessary condition follows from signed-area identities on four real points with increasing horizontal coordinates. The Lean proof tests the 15 four-label subsets as it extends partial masks, proves the enumeration has no duplicates, and counts exactly 908 candidates. For each of them, it supplies heights and checks the strict sign on every triple. The witnesses prove sufficiency. [Four-point geometry](lean/GridPacket.lean) · [Enumeration](lean/SixPackets.lean) · [Finite realization check](lean/SixRealization.lean)

The count of 908 rank-three signotopes on six labels is recorded in OEIS A006245. Manfred Scheucher’s 2019 comment gives the same single-sign-change definition and cites Felsner–Weil and Balko–Fulek–Kynčl. The checked two-grid atlas and its lower bound are the deliverables here. [OEIS A006245](https://oeis.org/A006245) · [OEIS source record](https://github.com/oeis/oeisdata/blob/main/seq/A006/A006245.seq)

The integer data file uses each decimal mask as a key. Its value has the form `[grid index, y1, y2, y3, y4]`, with grid indices starting at zero and y0=y5=0. Its SHA-256 is `7caf38ce489c653953400454989a6dab7bfc89f0d589a06033433c73021abf21`.

## Why one grid and its reflection fail

Write a,b,c,d,e for the five positive gaps, L for their sum, and Dᵢⱼₖ for twice the signed area. Define H = bdL − ace. Reversing the gap sequence preserves H. The following identity holds for every choice of heights:

    H D₀₁₃ = d(b+c)L D₀₁₂ − ac(b+c) D₀₄₅
             + ac(a+b+c+d) D₁₃₅ − a(b+c)L D₂₃₄.

Mask 32255 has D₀₁₃ positive and gives signs (+,−,+,−) to the four determinants on the right. Therefore it requires H>0. Mask 81918 also has D₀₁₃ positive and gives the opposite four signs, requiring H<0. Each mask has a checked integer realization. Neither one grid nor a grid together with its reflected copy can support both. Translating the columns leaves the argument unchanged, and scaling all five gaps by r>0 multiplies H by r³. [Lean certificate](lean/MirrorLower.lean)

## Reproduction

Python 3 suffices for an independent check of all 908 patterns and all 18,160 orientation signs. The optional per-grid census also requires a C++17 compiler and runs on the two selected grids and the equally spaced grid. For each individual grid, every claimed realizable pattern has a replayable integer sample. Every excluded pattern has a positive integer combination of the required signed-area rows that sums to the zero row. This proves that no real heights could satisfy those strict inequalities. The equally spaced grid exactly realizes 888 patterns. [Per-grid certificates](grid-audit.json)

```sh
python3 audit.py
python3 audit.py --counts
```

With Lean 4.33.1 and the project-pinned Mathlib available in the Lean search path, the following checks the enumeration, all witnesses, the general real-input theorem and the reflected-grid lower bound.

```sh
cd lean
export LEAN_PATH="$(pwd):$LEAN_PATH"
for module in GridPacket SixPackets SixRealization SixSigns SixPointAtlas MirrorLower
do
    lean -o "$module.olean" "$module.lean" || exit 1
done
```

The two real geometry theorems use the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The finite realization theorem uses `propext` and `Quot.sound`. The scope is labeled signs of planar point configurations with strictly increasing horizontal coordinates. This result supplies neither a seven-point atlas nor a global 33-point embedding theorem.

## Finding the witnesses

Fixing the horizontal coordinates makes each oriented area linear in the six heights. Subtracting an affine function lets the two endpoint heights be set to zero, leaving four unknowns. For a feasible strict sign assignment scale the heights until every signed area is at least one. The resulting polyhedron has no lines because the signed-area rows span four dimensions. Each vertex is determined by four independent signed-area equalities. The C++ search enumerates all choices of four rows and their signed right-hand sides, uses 3×3 cofactors to find a common-denominator height vector, and evaluates the twenty determinant signs in integers. The independent verifier only needs the resulting witnesses and refutations. [Search implementation](discovery.cpp)
