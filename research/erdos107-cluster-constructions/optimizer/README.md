# Exhausting the weights on small center configurations

Baek and Balko give a sufficient condition for replacing each point in a planar set by a cluster with no convex heptagon. In §6.3 they optimize the cluster sizes using a genetic algorithm. For seven vertices, we optimized the integers exactly on every increasing-horizontal-coordinate signature through eight centers. The separate SAT proof treats larger center counts. [Definition 13, Lemma 14 and §6.3](https://doi.org/10.4230/LIPIcs.SoCG.2025.13) · [Independent SAT proof](../weight-audit/README.md)

Let the centers be numbered in increasing horizontal order. Write s(i,j) for the largest size of a convex subset with leftmost center i and rightmost center j. The weights are nonnegative integers. The admissibility conditions are X(i)+Y(i) ≤ 6 and X(i)+Y(j) ≤ 6−s(i,j) for i<j. With F(t) the sum of binomial coefficients C(5,h) for 0≤h≤t, the guaranteed size of the construction is

    F(X(1)) + sum over 1<i<n of C(X(i)+Y(i),X(i)) + F(Y(n)).

For fixed X, each Y increases only its own term. Set Y(1)=X(n)=0. Every other Y(j) can be set simultaneously to the smallest of 6−X(j) and the bounds 6−s(i,j)−X(i) for i<j. Each X(i) has the finite upper bound min over j>i of 6−s(i,j). These observations make the depth-first enumeration exact.

The census assigns signs to the ordered triangles. For each four labels in increasing horizontal order the four triple signs can change at most once in lexicographic order. Each real drawing occurs in this enumeration. A four-subset is convex exactly when the signed affine dependence has a two-to-two sign split. A larger set is convex exactly when all its four-subsets are convex. The program groups all signatures by their endpoint maxima. For the counts specifically labeled realizable, the 96 excluded eight-point tables come from the previous classification. The 32-point upper bound also holds with all 96 restored. [Eight-point classification and sources](../../erdos107-eight-point-filter/eight/README.md)

At eight centers there are 1,232,944 formal signatures, 1,232,848 realizable ones and 27,662 distinct profiles among the formal signatures. Exactly 906,676 realizable signatures attain 32. Another 11,440 already contain a convex heptagon and have no admissible weights. Each profile is optimized independently. The eight-center computation visits 62,896,740 terminal weight choices. [All counts and SHA-256 digests](results.json)

Run `python3 replay.py > regenerated.json` in this directory, then compare with `results.json`. This requires Python 3.10+ and a C++17 compiler. The script verifies the inequalities and attained score for every recorded optimum.
