# Exactly 96 eight-label packet signatures are not realizable in their prescribed order

Consider eight planar points in general position, labeled so their horizontal coordinates are strictly increasing. The signature records the orientation of each of the 56 increasing triples. A rank-three signotope is a declaration of these signs for which the four increasing triples on each four-label subset change sign at most once in lexicographic order.

Of the 1,232,944 eight-label rank-three signotopes, exactly 96 cannot be realized by planar points with the prescribed increasing horizontal order. The remaining 1,232,848 signatures are realizable. All conditions on the coordinates are strict, so rational approximation and a common positive rescaling give integer coordinates for every realizable signature. The count concerns the prescribed order of the labels. The proof combines the published classification of nine-element uniform rank-three oriented matroids with an explicit finite census. [Census](census.json) · [96 signatures and their short exclusions](eight-rules.json) · [NumPSLA enumeration of the 1,232,944 candidates, Table 1](https://arxiv.org/html/2503.02336v1)

## Why the terminal extension is an oriented matroid

For an eight-label signotope χ, add a ninth, last label u and prescribe χ(i,j,u)=+ on every increasing pair of old labels. Extend by antisymmetry, setting triples with repeated labels to zero. An old increasing quadruple obeys its original rule. An increasing quadruple involving u has the signs χ(i,j,k),+,+,+, which obey the rule. The resulting nine-label table is uniform.

A direct five-label check considers the ten signs of the increasing triples. Exactly 62 of the 1,024 masks satisfy the four-point rule on all five quadruples. For each of the five choices of pivot p, let a,b,c,d be the other four labels in increasing order. The signs of

    [pab][pcd],  −[pac][pbd],  [pad][pbc]

include both a positive and a negative term. Lean checks this implication by kernel reduction with no axioms, across all five pivot choices. Permuting a,b,c,d permutes the three terms and can reverse all their signs together. [Lean proof](ReviewFive.lean) · [Independent replay of 310 pivot checks](review.py)

There is also a direct route to the full rank-three chirotope axiom. Every six-label restriction of this nine-label table satisfies the packet conditions, so the previously checked two-grid theorem gives a real vector realization on that restriction. The signed basis-exchange axiom involves at most six labels. On each such subset it follows from the determinant identity

    [abc][def] = [dbc][aef] + [ebc][daf] + [fbc][dea].

All six-label restrictions therefore obey every instance of the axiom, including those with repeated indices. The uniform alternating nine-label table consequently defines a rank-three oriented matroid. This argument requires only the existing finite six-label realization theorem and a determinant identity. [Six-label realization theorem](https://github.com/attaboy11/open-math-agents/tree/4736169fa5e71db03e2d6a39991cbd2eadccf04a/research/erdos107-variable-gaps/atlas/lean)

## Why realizability of the extension is equivalent

Given points (xᵢ,yᵢ) in the required order, take homogeneous vectors vᵢ=(1,xᵢ,yᵢ) and u=(0,0,1). The old determinants are signed twice-areas, and [vᵢ vⱼ u]=xⱼ−xᵢ>0 for i<j.

Conversely, take a real realization of the extended chirotope and write D=[v₀ v₇ u]>0. For each old label define

    Aᵢ=[vᵢ v₇ u],   Bᵢ=[v₀ vᵢ u],   Cᵢ=[v₀ v₇ vᵢ],   sᵢ=Aᵢ+Bᵢ.

These three values are the coordinates of D vᵢ in the positively oriented basis v₀,v₇,u. At labels 0 and 7 the denominators sᵢ equal D. At every interior label both Aᵢ and Bᵢ are positive. Set Xᵢ=Bᵢ/sᵢ and Yᵢ=Cᵢ/sᵢ. Then

    Xⱼ−Xᵢ = D [vᵢ vⱼ u] / (sᵢ sⱼ),
    area(i,j,k) = D² [vᵢ vⱼ vₖ] / (sᵢ sⱼ sₖ).

The first identity gives the required increasing order. The second preserves every old triple sign. The terminal extension may be obtained from a real representative of its reorientation class by undoing the permutation, multiplying individual vectors by −1 as needed, and choosing the global determinant convention. The complete vector-to-affine equivalence, including both determinant identities, passed Lean 4.33.1. [Lean proof](ReviewChart.lean) · [Axiom audit](review-chart.log)

## Exactly one projective obstruction

The published classification states that every simple arrangement of nine pseudolines except the simple non-Pappus arrangement is stretchable. Felsner and Goodman give this as Theorem 5.3.3, crediting Jürgen Richter; their §5.1 explains the correspondence between projective arrangements up to isomorphism and reorientation classes of rank-three oriented matroids. Independently tabulated counts are 4,382 uniform reorientation classes and 4,381 realizable classes. A reorientation class here allows arbitrary permutations and sign changes on individual elements. [Felsner–Goodman, Theorem 5.3.3](https://page.math.tu-berlin.de/~felsner/Paper/pseudol.pdf#page=11) · [Finschi, Tables 6.4–6.5](https://finschi.com/math/publ/2001-08-31_Finschi_A-Graph-Theoretical-Approach-for-Reconstruction-and-Generation-of-Oriented-Matroids.pdf#page=162) · [Fukuda–Miyata–Moriyama, Tables 1–2](https://doi.org/10.1007/s00454-012-9470-0)

The project’s reference table for the unique nonrealizable reorientation class is Ringel’s simple non-Pappus arrangement. Enumerating its signed relabelings and retaining the nine-label packet-compatible tables gives 7,464 distinct presentations. The independent replay selects just those with ninth label u and all 28 terminal pair signs positive. There are 96. Deleting u yields exactly the published list of 96 eight-label signatures. Every other eight-label signotope therefore has a realizable terminal extension and, by the chart above, a planar realization in its prescribed horizontal order. The independently checked short rules agree with membership in the 96-element list on all 1,232,944 candidate signatures. [Orbit enumeration](../orbits/README.md) · [Terminal projection receipt](review.json) · [Census](census.json)

The external classification supplies the global existence implication. The Lean files here check the five-label Grassmann–Plücker implication and the terminal representation equivalence. They do not formalize the published classification. This result characterizes eight-label signatures and leaves the 33-point convex-heptagon question open.
