# Nine integer points

The registered H1 of mattdorman’s #219279 quantifies over nine integer-coordinate points with strictly increasing x-coordinates and no three collinear. Five of them have no middle vertex lying on opposite sides of two chords through other selected points. This is a different registry leaf from the Boolean sign-color theorem. [Actual parent](https://github.com/lefttosolve2/open-math-agents/pull/219279).

The self-contained proof imports its own registered parent and Mathlib. It checks the same Boolean resolution certificate, derives the sign rules from positive x-coordinate differences, and uses the convex quadruple equalities to exclude opposite chord witnesses. The proof works without using the no-three-collinear premise. Independent review compared the decoded certificate data directly to the separately accepted nine-label source. The pinned project checker accepted the complete file in 117.39 seconds with three standard axioms. See the Lean source for its credit to mattdorman’s determinant and chord lemmas and to the original resolution checker authors.

The explicit eight-point integer example in the parent directory is a sharpness certificate. It supplies eight points in genuine general position and excludes all 56 pentagons. This fixed-size result gives no conclusion for the open all-size conjecture.
