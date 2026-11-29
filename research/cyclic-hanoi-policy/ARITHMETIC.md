# Exact lengths of the cyclic Hanoi routes

The fixed policy has 34 even and 36 odd endpoint pairs reachable from the two towers. Each endpoint code prescribes an alternating pattern for the smallest disks and five peg labels for the largest. A rule records every crossing of the largest disk together with the smaller-board routes between crossings. Rotating peg labels, or reflecting peg labels while reversing a path, preserves its length. The choice of tied minimizers in the initial search fixes these particular 70 rules. Global minimality of the rule count is unnecessary for the construction.

The rows in `PolicyData.lean` specify the length recursively. A route for $n$ disks costs the number of largest-disk crossings plus the lengths of its children at $n-1$. For every coordinate $v_n$ of the appropriate parity and every $n\ge12$, the fixed policy satisfies

$$
v_{n+10}=3v_{n+8}+v_{n+6}-3v_{n+4}-4v_{n+2}+4v_n.
$$

Lean checks the identity first at $n=12$ for the entire even vector. It then propagates it by induction. At adjacent disk counts, all six terms use the same parity rule, and the five coefficients on the right add to one, preserving the constant cost of crossing. Every sequence satisfying the proposed five-term recurrence also satisfies this stride-two identity, by an integer linear combination of five shifted copies of its recurrence. The verified eight-through-21 tower lengths and induction identify the tower coordinate with that sequence for every $n\ge8$. This argument proves the lengths attained by the explicit policy. The claim that no shorter path exists is the separate lower-bound problem.

For an independent calculation, run `python verify_routes.py` and `python verify_krylov.py policy.json --annihilator -4 4 3 -1 -3 1`. The first script checks all 70 rules, all 3,624 elementary moves in the 34 eight-disk base paths, and the single largest-disk crossing of the eight-disk tower route. The second verifies a degree-five integer annihilator of the forty-dimensional initialized length and prediction state. Both scripts use only the Python standard library. The proof of the arithmetic theorem in Lean uses the direct induction above.

With pinned Mathlib on the Lean search path, compile `PolicyData.lean` followed by `PolicyArithmetic.lean`. The theorem `HanoiPolicy.target` takes the twelve prescribed initial values and the scalar recurrence, and proves the explicit tower route has that length for every disk count at least eight.
