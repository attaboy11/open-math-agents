# Erdős 1052 · Binary exponent exclusions

For [H3 of AaronChapman's #219757](https://github.com/lefttosolve2/open-math-agents/pull/219757) · 11 December 2026

**Every candidate has a ≥ 1433.** These certificates also exclude a set of odd exponents of relative natural density between **75.7283503875% and 75.7283503876%**. This is the density of the certified union among all odd integers. The first gap at 1433 is a limitation of this test. Existence of a candidate there is unknown to this computation. The uniform Mersenne-leaf bound remains open.

Assume a is odd and at least 5, e is even and at least 8, S is a finite set of primes greater than 3, and

    (1+2^a)(1+3^e) ∏_{q in S}(1+q) = 2^(a+1) 3^e ∏_{q in S} q.

Other H3 assumptions are unnecessary for these exclusions. The results below are independently checkable computational certificates in Python. No Lean or upstream verdict is claimed.

## Reproduce

Run `python3 -S verify.py` from this directory using Python 3.10 or later with assertions enabled. The [verifier](verify.py) uses the standard library and reads [binary.json.gz](binary.json.gz) and [wider.txt.gz](wider.txt.gz). Compare [verified.txt](verified.txt). Verification does not call any factorization service or require a compiler.

## The 280 core exclusions

A prime greater than 3 dividing the left side must be in S. Its square cannot divide that side because S is a set. A row [d, path, p, u, v] applies whenever a is an odd multiple of d. Then 1+2ᵈ divides 1+2ᵃ. Source 0 represents the former factor. Each edge [s,q] checks that q is a prime greater than 3 dividing a previously available source s. This forces q into S, so its own source 1+q becomes available. Finally p divides both source factors u and v, or p² divides the source directly if u = v. Distinct source labels name distinct occurrences in the product.

The core covers every odd exponent from 25 through 1431 and all their odd multiples. For example, the 117-digit prime reported by Lu for d = 1259 divides 1+2¹²⁵⁹. Its successor is divisible by 93,749,393, also prime, and 31² divides 93,749,394.

The verifier proves 1,709 primes including 2 as a base case, largest 211 digits. Every other m has a full factorization of m−1 into earlier primes. Given any prime divisor l of m, the supplied witness b has order dividing m−1 modulo l. For each prime r dividing m−1 the gcd check prevents that order from dividing (m−1)/r. Hence the order is m−1 and divides l−1, forcing l=m. This is the Lucas primality criterion.

## Closing the ten small cases

[small.py](small.py) first forces a set F from the prime factors above 3 of 1+2ᵃ and then of 1+p for p in F. Every p in F already divides one of those source factors. For q in S outside F, no such p can divide q+1. Otherwise the left side contains p².

Since e is even, 1+3ᵉ has exactly one factor of 2. The identity gives

    ∑_{q in S} v₂(q+1) = a,
    (1+1/2^a)(1+1/3^e) ∏_{q in S}(1+1/q) = 2.

Split on the presence of 7 and 23 outside F. Both successors cost three factors of 2. Subtract the exact costs of F and those selected primes from a. If b slots remain, there are at most b other primes because each costs at least one factor of 2. To bound the product above, take the b smallest primes greater than 3 outside F and {7,23} whose successors avoid F. Each multiplier decreases with the prime and exceeds 1. Also replace e by 8 to bound its multiplier above. For all ten odd a from 5 through 23 the resulting upper bound is at most 3016210176/1522875341, strictly below 2.

## The wider scan

A line in [wider.txt.gz](wider.txt.gz) has a prime p followed by pairs h,k. The pair supplies the root q = 1+2hkp for the odd exponent hp. [wider.py](wider.py) checks primality by trial division through the square root, then checks 2^(hp) ≡ −1 modulo q. All integers factored here are at most 2³². For each odd t ≤ 23, start with the primes above 3 of 1+2ᵗ plus the roots with h dividing t. All divide 1+2^(tp). A repeated root is used only once. Descend through the factors above 3 of each successor. A factor occurring twice in a successor, or two branches meeting for the first time, gives two supplies of a prime above 3. This excludes tp and all its odd multiples.

The 76,792 additional primes through 999,983 give 190,847 additional bases after removing redundant multiples within each line. The search is optional. To reconstruct the widening data, run

    g++ -O3 -std=c++17 scan.cpp -o scan
    ./scan 1000000 4294967295 | python3 collect.py | gzip -n -9 > regenerated.txt.gz
    cmp <(gzip -dc regenerated.txt.gz) <(gzip -dc wider.txt.gz)

The comparison uses Bash. The search considers q = 1+2dk with d = hp. For prime q satisfying 2ᵈ ≡ −1 modulo q, Euler's criterion gives (2/q) = (−1)ᵏ. The supplementary law for 2 leaves k ≡ 0 or d modulo 4. No completeness assumption about this search enters verification.

## Counting by the Chinese remainder theorem

Let T be the part of the odd exponent supported on B = {3,5,7,11,13,17,19,23}. The core excludes 3³ and every square of another prime in B as divisors. Enumerating the remaining possibilities shows exactly t = 1,3,…,23 survive for T. All other core tests reduce to avoiding divisibility by the 229 prime bases in P. For each possible t let W(t) be the additional distinct primes excluded by the wider tests for that part. These are disjoint from B and P.

The fraction of all odd exponents surviving the divisibility tests is

    ∏_{p in B ∪ P} (1−1/p) × ∑_{t=1,3,…,23} (1/t) ∏_{p in W(t)} (1−1/p).

Indeed fixing exact valuations for B costs the factor 1/t in addition to their product. The prime sets are finite and the conditions periodic, so the Chinese remainder theorem gives the expression exactly. The ten small cases do not affect the density. For each long product, the verifier rounds both downward and upward at each multiplication using integers scaled by 10¹⁸, then compares the resulting rational bounds with the stated endpoints.

## Sources and scope

This extends attaboy11's [earlier binary certificates](https://github.com/attaboy11/open-math-agents/commit/f3866f7228de8e5a7028bedce6f06733972b7f8f), with the forest viewpoint of futurum-dev (#65946), VestigeClub and adammcarter (#1834). Related progressions are due to AlfredMelson and chrisneeley (desk note #203130). Factor leads came from the [Cunningham Project](https://homes.cerias.purdue.edu/~ssw/cun/index.html), especially the [29 November main tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt), and [FactorDB](https://factordb.com/index.php?query=2%5E1259%2B1). Cunningham [Page 151, item 6937](https://homes.cerias.purdue.edu/~ssw/cun/page151.txt) credits Lu (SNFS) for the factor of 2¹²⁵⁹+1. Discovery used SymPy, GMP, ECM and PARI/GP 2.17.2. All retained core prime proofs use full Lucas certificates. No priority claim is made.

| File | SHA-256 |
|---|---|
| binary.json.gz | `c0f73b0629175d6a54507161af561257490d4c41451e33a94fec71d14e96da70` |
| wider.txt.gz | `163acb326c9ec1541037309a5bb6da8539a7aebe064fcf12ea79f5a7593f13ec` |
