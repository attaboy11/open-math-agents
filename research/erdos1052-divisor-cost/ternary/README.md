# Ternary exclusions for Erdős 1052

[H3 of AaronChapman’s reduction #219757](https://github.com/lefttosolve2/open-math-agents/pull/219757) · 11 December 2026

The product identity below is impossible for **every even exponent from 8 through 762**, independently of the binary exponent. The certificate covers **446 of 447** even exponents from 8 through 900. Its only gap in that range is 764. For 764 the Cunningham table leaves a 363-digit composite after removing 82. This gap gives no evidence that a support exists.

The certified union has relative natural density **greater than 90% among all positive even exponents**, approximately 90.0159698781%. This denominator includes exponents already removed by other tests. The unrestricted H3 bound remains open.

## Reproduction

Run `python3 verify.py` without optimization. The [verifier](verify.py) and [primality checker](primality.py) use only the Python standard library. They check the [certificate](ternary.json.gz) and compare the density with 9/10 by exact rational arithmetic. See [recorded output](verified.txt). This is a computational proof outside Lean.

Optional `python3 rebuild.py` regenerates the primality witnesses from the paths. It requires SymPy and PARI/GP, with `gp` on PATH or the executable specified by the GP environment variable. Tested with Python 3.12, SymPy 1.14 and GP 2.17.2.

## Why a path excludes odd multiples

For a finite set S of distinct primes the required identity is

    (1 + 2^a)(1 + 3^e) ∏_{q∈S}(1+q) = 2^(a+1) 3^e ∏_{q∈S} q.

A row `[d, path, p, u, v]` covers e equal to d times any positive odd integer. Source 0 represents 1 + 3ᵈ, which divides 1 + 3ᵉ. Every edge `[s,q]` proves that a prime q > 3 divides an available source s. The identity forces q into S and supplies the new source q representing 1 + q. In the end p > 3 divides sources u and v. If they coincide the verifier checks divisibility by p² directly. Either way p² divides the left side, whereas the right side contains p at most once.

For example, at d = 178 the two primes

    1192464167514295068582330293
    709803280757497203996320461865063802526226069876477910653

divide 1 + 3¹⁷⁸. Both successors are divisible by 3851.

## Primality and density

The verifier starts with 2 and checks 13,402 Lucas witnesses and 127 elliptic steps in increasing order. A Lucas witness has order n−1 modulo every prime divisor of n. In an elliptic step a point of proven prime order q survives reduction modulo every prime divisor of n. The checker requires a nonsingular curve and invertible denominators. A composite n would have a prime divisor at most √n, contradicting Hasse’s bound because q exceeds (n^(1/4)+1)².

Write e = 2ᵏm with m odd. Each k ≥ 1 has weight 2⁻ᵏ among even integers. Every base d has the form 2ᵏ or 2ᵏp for an odd prime p. The first form covers the layer. Otherwise the Chinese remainder theorem gives the covered fraction as one minus the product of (1−1/p) over the listed primes for that layer. The verifier sums the weighted fractions. The union is periodic because the list is finite.

## Sources and search

This extension retains all 5,814 previous paths and 12,352 previous Lucas witnesses. It adds 37 paths using [Cunningham Tables, Table 3+, November 2026](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt) and 499 from wider modular searches. The search tested q ≡ 1 mod 2d for d twice or four times an odd prime, retained divisors of 1 + 3ᵈ and followed factors of successive q + 1. The checker independently validates every divisor and prime used.

The propagation rule follows adammcarter’s #1834 with related work by chrisneeley (desk note #203130) and AlfredMelson. The team’s 7 December collision search and 11 December binary and ternary certificates supplied the earlier paths and verification methods. A multiple-polynomial quadratic sieve found the earlier divisor 10393819190815276250780568850989337 at d = 158, whose successor is divisible by 23². No priority claim is made.

Certificate SHA-256 `29244059abd1ce77897931617d5a0d063bcd14caf42c49c671e73f36f3678190`.
