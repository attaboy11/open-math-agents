# The analytic implication for OEIS A014201

The sequence counts nonzero integer pairs satisfying x²+xy+y² ≤ n. Benoît Cloitre conjectured an error of order at most n^(1/4+ε) in the lattice-point count after subtracting 2πn/√3. Dugongue formalized the sequence and the parent reduction is registered in #143983. [Sequence and source](https://oeis.org/A014201) · [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/143983)

Our proof closes the following implication in the H1 subproblem. Suppose that for each integer k ≥ 1, the discrepancy D(n) eventually satisfies |D(n)|^(4k) ≤ n^(k+4). For any ε > 0, take k > 1/ε. At n ≥ 1, taking the positive 4k-th root gives |D(n)| ≤ n^(1/4+1/k) ≤ n^(1/4+ε). The displayed implication covers the exact requested range 0 < ε < 1/4. The power bounds themselves remain a separate problem. [Submitted proof source](proofs/oeis-a014201.R1.H2.R1.H1.lean) · [Pinned project checker verdict](verdict.json)

The project checker accepted the theorem against its merged parent and reported only propext, Classical.choice and Quot.sound. The status of the upstream submission is recorded in the main report.
