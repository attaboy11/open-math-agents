# Exact verification of a two-dimensional translation cover

The input supplies fixed points, the labels of the moving block and ordered seven-vertex witnesses. A moving point receives the common translation $(u,v)$. The verifier recomputes every determinant from the coordinates and labels. It ignores any precomputed facets or sample placements in the input.

Three points have affine orientation in $(u,v)$ because every quadratic term contains the common translation crossed with itself. For each proposed polygon, every other vertex must lie strictly to the left of each oriented edge. These inequalities characterize a strictly convex counterclockwise polygon. Each nonconstant boundary is a collinearity of three original points. At a general-position placement all of their signs are locally constant. If a placement is missed, a whole open cell is missed.

The checker subtracts witness regions from a square using exact homogeneous integer coordinates. Rational boundary intersections are formed by cross products and integer greatest common divisors. Cells of zero area can be dropped because a missed general-position placement has an open neighborhood. A permanent collinear triple receives a separate vacuity report.

The square is sufficient for the entire plane. Normalize all boundary lines to primitive integer coefficients of absolute value at most $H$. Cramer's rule puts every finite intersection of nonparallel lines inside the open square of half-width $2H^2+2H+3$. In an arrangement containing two nonparallel directions, the closure of each open cell is a pointed two-dimensional polyhedron and contains a vertex. With just one parallel family, the intercept on a transverse coordinate axis has absolute value at most $H$. Thus every open cell meets the square.

If a cell remains, the program chooses an exact rational sample from a positive-area triangle inside it, avoiding every collinearity. A separate monotone-chain convex-hull routine enumerates subsets and prunes supersets of a nonconvex subset, whose interior point can never become extreme after more points are added. Use the `--at U V` option to run this directly for any rational translation.

Run `python verify.py ../translation/A.json`, and similarly for F and P. Run `python test_verify.py` for exact examples covering convexity, reversed cyclic order, a genuine heptagon-free sample, the affine determinants and a union missing only a boundary.
