### Exhaustive finite test for OEIS A268084

The executable verifies the low-type classification computationally. It is independent of Lean and does not establish an unbounded result.

    g++ -O3 -std=c++17 -mavx2 verify.cpp -o verify
    ./verify 0 19
    python3 independent.py

Run on an x86 processor with AVX2. The Python cross-check independently constructs all prefix sets for k=0 through 8. Its prefix counts and full completions agree with the optimized program.

Complementation preserves the number of types, the mixed condition and alternation. We may therefore start each word with 0. Let P(i) count ones in the prefix of length i. All newly occurring squares when appending a bit are suffixes. The suffix of length 2b is an Abelian square precisely when 2P(i−b)−P(i−2b)=P(i). The count in each half is then y=P(i)−P(i−b). We store the indicator of each pair (b,y), rolling back only additions on leaving a search branch. A prefix exceeding k types can never reach the target. The program counts every prefix surviving this bound including the empty word.

Vectorization compares the last 32 (or 64) candidates for b simultaneously. The second prefix table separates even and odd i to load P(i−2b) contiguously. The comparison is in bytes, with no false positive from modular arithmetic since the unsigned count difference between the two b-bit halves is bounded by b<64 in absolute value. Unused lanes are masked out. A completion is a failure if it has fewer than k types, or if it has both a mixed type and a half-length-one type. The latter is equivalent to being mixed and containing an equal adjacent pair.
