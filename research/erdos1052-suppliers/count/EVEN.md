# Even binary exponents through 354

Consider a finite set S of distinct primes above three and natural exponents a and e satisfying

    (1+2ᵃ)(1+3ᵉ) ∏(1+p) = 2^(a+1) 3ᵉ ∏p,    p in S.

**No even a from 18 through 354 is possible.** The same test excludes 10, 12 and 14. There is no condition on e or on the number of suppliers of three. This arithmetic certificate is outside Lean.

The [previous odd-exponent certificate](https://github.com/attaboy11/open-math-agents/tree/ba4e29c7f5c7280639225d7496a32cd7408fa26a/research/erdos1052-divisor-cost/binary) uses the same collision test on odd a from 25 through 1431. Its collision rows do not require even e. Combining just those rows with this computation gives **a ≥ 356 whenever a ≥ 25**.

## Reproduction

Run `python3 verify_even.py` in this directory with assertions enabled. Compare against [even.txt](even.txt). The [checker](verify_even.py) reads [even.json](even.json) using only Python’s standard library and the included [primality code](primality.py).

Each prime p greater than three that divides a factor on the left must belong to S. Moreover it divides the entire product on the left only once. In a row [d, edges, p, u, v], the exponent a can be any odd multiple of d. The factor 1+2ᵈ divides 1+2ᵃ and is represented by source 0. Other source labels q represent 1+q. In order, each edge [s,q] proves that the prime q greater than three divides a known source, forcing q into S. The final prime p divides both sources u,v or its square divides a single source if u=v. Thus no solution can realize this row.

At a=148, for example, the prime (2¹⁴⁸+1)/17 has a successor divisible by the primes 212480658612043 and 4165886582664473059. Both successors are divisible by 47.

Each Lucas step proves that a unit has order n−1 modulo every prime divisor of n using a complete certified factorization of n−1. Each elliptic step verifies a nonsingular curve and a point of prime order q greater than (n^(1/4)+1)² modulo every prime divisor of n. All inverses in these operations are required to exist modulo n. For a composite n the least prime divisor would be at most √n, contradicting Hasse’s bound. The certificate uses 318 Lucas and 32 elliptic steps, with 2 as the starting prime.

## Sources

The repeated-prime test follows adammcarter’s #1834 and related work by chrisneeley and AlfredMelson. Discovery used the [Cunningham Tables, November 2026](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt), tables 2LM and 2+(4k), SymPy and PARI/GP. The elliptic steps use PARI/GP’s primecert output. The earlier ternary certificate supplied the primality verifier. The replay verifies the witnesses independently of these discovery tools.
