# Euler series and the packed divisor-sum stream

These Lean modules relate the formally defined divisor sums to the sparse expansion of Euler's pentagonal-number product. They prove its logarithmic derivative identity at the finite truncation, balance the sparse sum in a binary tree, and justify the low-bit reciprocal and the packing into 32-bit lanes. MaskAdapter connects the packed computation to the finite mask assertions for the two registered ranks.

EulerSigma, EulerCancel, EulerBridge and EulerLanes develop the divisor series and lane identification. EulerPent, PackedCompute, SparseCoefficients, TreeCorrect, Aggregate, ArithmeticCert and MaskAdapter provide the sparse checked implementation and its bridge. Scout7 supplied the Newton inverse, qreview the divisor-series bridge, finite7 the sparse pentagonal computation, root the lane comparison and rank implication, and opp7 the sharp divisor-sum bound used to limit each collision. The branch records compiled components and their axiom audits. A concrete full-size acceptance receipt must separately cover the computation for the largest required index.

[Underlying sources and mathematical attribution](../README.md). [Verified Newton inverse](../packed-inverse/README.md). [Original rank implications](../packed-ranks/README.md).

For a complete component replay, first build the parent statements, bounds and packed rank modules in the order from the [first-eight replay](../first-eight/replay.sh). Add their outputs and the current directory to LEAN_PATH. Compile Newton from the packed-inverse directory followed by EulerPent, EulerSigma, EulerCancel, EulerBridge, EulerLanes, PackedCompute, SparseCoefficients, TreeCorrect, Aggregate, ArithmeticCert and MaskAdapter. Use Lean 4.33.1 and its pinned Mathlib.
