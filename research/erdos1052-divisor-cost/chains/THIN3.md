# Extending the three-leaf exclusion

This is an integer computation for the stable supports in pairs.md. It uses the same finite choice rule as thin.py and the endpoint argument proved there. It is independent of the separate two-leaf search. All leaf counts include charged leaves. No Lean replay is claimed.

## Result

For every integer charge budget 0 ≤ J ≤ 63 the stable support must have at least four leaves. The original Python run stopped at J=22 because of its one-million-call guard. The C++ implementation now exhausts this and all the stated larger cases. This gives a necessary condition for a hypothetical unbounded family. It does not show that the required uniform upper bound on Mersenne leaves exists.

## Reproduction

Use a 64-bit Linux build of g++ with GMP development headers, the C++ GMP library and a compiler supporting unsigned 128-bit integers. For a serial run use

    g++ -O3 -std=c++17 thin3.cpp -lgmpxx -lgmp -o thin3
    ./thin3 0 63 > replay.txt
    diff thin3-results.txt replay.txt

The two ranges can be checked in parallel on two CPUs. In a POSIX shell run

    ./thin3 0 47 > lower.txt & first=$!
    ./thin3 48 63 > upper.txt & second=$!
    wait "$first" && wait "$second" && cat lower.txt upper.txt > replay.txt
    diff thin3-results.txt replay.txt

Each result row records the leaf allowance 3, J, number of recursive calls, greatest depth with positive remaining deficit and number of calls made in the arbitrary-precision fallback. The full run used 122,236,204 calls, including 1,004,168 fallback calls. The largest surviving depth was 47. The measured times for completed rows were approximately 86 seconds for J=0–47 and 118 seconds for J=48–63. The latter includes a fresh complete run of J=63 after a timed probe ended during that case. The timing lines go to standard error. An arithmetic or resource guard aborts with a nonzero exit and emits no result row for the affected J.

## Arithmetic audit

At each node the current frontier f and unused leaf allowance l satisfy 1 ≤ |f|+l ≤ 3. The search starts with f empty and l=3. Taking an empty child subset costs one leaf, and taking a nonempty subset consumes at least one frontier prime. This invariant bounds all fixed arrays and subset masks.

Let h be the unused charge budget. The stored binary exponent b includes floor(log₂(3^(J+1))) and all powers of two spent so far. The remaining inverse-abundance deficit is E/A, where A=3^(h+1)∏f and E=A−2^b. All of these values and the division bounds use exact GMP integers. E≤0 excludes the state. Otherwise put C=|f|+l. For the next vertex z the strict interval A/E < z+1 < 2CA/E is tested with lower bound floor(A/E) on z and upper bound H=floor((2CA−1)/E) on z+1. Since E>0 and C≥1, floor(A/E)≤H.

Whenever H fails to fit a 64-bit unsigned long, the whole subtree is transferred to arbitrary precision. The fast path checks every product against H by division before multiplying. It checks shift widths and only doubles a successor after verifying that it does not exceed H/2. Fermat rejections use bases 2, 3, 5 and 7 with a full unsigned 128-bit intermediate for two 64-bit factors, or GMP modular exponentiation for larger operands. Hash collisions merely trigger recomputation because the entire integer key is compared. The unsigned wrap in the hash is intentional. Fermat pseudoprimes can add work, never remove a genuine witness.

The resource guards are one billion calls per budget, depth 256 and a 16,384-bit bound on the successor interval in the fallback. Thus the cumulative binary exponent fits a signed 32-bit integer even at the depth limit. No guard fired for any recorded row.

## Cross-checks

The first four columns agree with the original Python output for J=0 through 21. An independent traversal using arbitrary precision for every candidate interval also matched all three budgets 22 through 24. It can be repeated with

    g++ -O3 -std=c++17 -DRECHECK thin3.cpp -lgmpxx -lgmp -o recheck
    ./recheck 22 24 > check.txt
    sed -n '23,25p' thin3-results.txt | cut -d ' ' -f1-4 > expected.txt
    cut -d ' ' -f1-4 check.txt | diff expected.txt -

The fifth column is excluded in that comparison because the cross-check deliberately uses the fallback on every call.

As a separate check, the Python search with its state limit raised to three million at J=22 produced exactly the same 2,067,385 calls and depth 33. With thin.py in the same directory, run

    python -c 'from thin import exclude; print(3,22,*exclude(22,3,limit=3000000))'
