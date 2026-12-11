# Odd ternary exponents from 9 through 237

This separate computation concerns the unitary-perfection equation

    (1+2ᵃ)(1+3ᵉ) ∏(1+p) = 2^(a+1) 3ᵉ ∏p,    p in S,

where S is a finite set of primes above three. The collision test here does not constrain a or the number of suppliers. This is an auxiliary odd-e computation, independent of the registered H3 case requiring e even.

Run `python3 -I verify_odd.py` with [odd.json](odd.json) next to the [verifier](verify_odd.py). This requires only the Python standard library. Compare against [odd.txt](odd.txt). The calculation uses integers and checks all 345 primes, counting the base 2. Each subsequent Lucas certificate gives a complete factorization of n−1 over previously proved primes and a unit of order n−1 modulo every prime divisor of n. This is possible only for prime n.

## Collision rule

The product identity implies that every prime above three appearing on the left must be in S and must appear exactly once. A certificate row [d, edges, p, u, v] applies to e any odd multiple of d. Source 0 stands for 1+3ᵈ, which divides 1+3ᵉ. Every other source q stands for 1+q. Each directed edge [s,q] verifies that prime q above three divides the indicated source, already known to occur, so q must belong to S. The final p above three divides two different sources u and v, or its square divides the indicated source if u=v. Both are impossible. The 63 base certificates exclude 112 of the 115 odd exponents from 9 to 237.

## Exact remaining closures

For the other three e, the indicated vertices constitute all of the primes forced by starting at 1+3ᵉ and recursively taking prime factors above three of successors. To verify this, remove the factors 2 and 3 from 1+3ᵉ. At each vertex p in descending order, remove one factor p from the current integer and multiply in the part of p+1 coprime to six. Each removal must succeed and the final integer must equal 1. This shows both that every listed prime is forced and that no further forced factors remain. Each listed prime has used its unique occurrence, so it cannot divide any other successor or the binary source.

| e | Full forced set | Suppliers (primes 2 modulo 3) | Total valuation at 3 of forced successors |
|---|---|---|---|
| 11 | 7, 17, 67, 83, 331, 661 | 17, 83 | 3 |
| 13 | 5, 7, 13, 17, 19, 103, 617, 398581 | 5, 17, 617 | 4 |
| 19 | 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917 | 5, 11, 23, 131, 389 | 5 |

Passing the closure check gives no existence claim.

## Sources

The collision test follows adammcarter’s #1834 and the earlier ternary-exponent search credited to chrisneeley and AlfredMelson. Seed-factor discovery used [Cunningham Tables, 3+, November 2026](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt). SymPy was used in discovery and generation. Neither the tables nor SymPy are trusted by the verifier. This is an arithmetic certificate outside Lean.
