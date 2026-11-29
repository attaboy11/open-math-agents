# A fixed seven-point cup and a fixed eight-point cap

For every real exponent d ≥ 2 and every real t, at least one of these two fixed sets is in strictly convex position after replacing Y[i] by Y[i]+t·i^d.

- The labels 0, 2, 3, 4, 5, 6, 7 form a lower convex chain.
- The labels 1, 2, 3, 9, 11, 13, 17, 18 form an upper convex chain.

The statement holds even if some other triple becomes collinear. The extra vertex in the cap makes it explicit that either the same original seven survive or at least eight points of the second set are in convex position.

Run `python verify_two.py` beside `two-polygons.json`. Only the Python standard library is required. The verifier bounds the gap between each of the 35 cup thresholds and each of the 56 cap thresholds, giving 1,960 strict comparisons. Dyadic arithmetic covers 151 intervals whose union is [2,64]. Monotone bounds on ratios of exponential terms cover all real d ≥ 64. The construction and interval argument are given in the accompanying README.
