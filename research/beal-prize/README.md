# Two prime ranges and an infinite family in the Beal conjecture

The Beal conjecture says that if three positive perfect powers satisfy Aˣ + Bʸ = Cᶻ with x, y, z all greater than two, the three bases have a common prime factor. We tested possible counterexamples to this statement. The American Mathematical Society holds the $1 million Beal Prize and applies its own award rules. The full conjecture is open. [Official rules](https://www.ams.org/profession/prizes-awards/ams-supported/beal-prize-rules) · [Registered problem](https://lefttosolve.com/p/BealConjecture.beal_conjecture)

## No counterexamples with bases 2 and two primes between 100,000 and 101,000

There are 81 primes in this interval. Choosing two distinct ones, then choosing which of the three bases is on the right, gives 9,720 equations. **None has a solution with all three exponents at least three.** The assertion covers arbitrarily large exponents. [Counts](large-support/complete.json) · [Independent replay](large-review/README.md)

For 9,667 choices we obtained a contradiction modulo an explicit integer. At a prime dividing one of the bases, that term vanishes and the other two powers must agree up to sign. The exponents satisfy a linear congruence in the cyclic group of units of that prime. At small auxiliary prime powers we enumerated powers from exponent three. Combining the restrictions preserves the requirement that the same exponents work at every modulus. A second implementation used subgroup orders independently of the first implementation’s primitive-root logarithms. It verified which cases were first eliminated at each of the 14 stages. [Search](large-support/joined.py) · [Certificates](large-support/joined-certificates.json) · [Independent checker](large-review/joined_check.py)

The remaining 53 pairs are precisely those with q−p = 2ᵏ, k ≥ 3, and output q. Each has the positive-exponent solution 2ᵏ + p¹ = q¹. For example, 2⁴ + 100,003 = 100,019. Theorem 1.1 of Maohua Le, Reese Scott and Robert Styer shows that, outside six small exceptional triples, a second positive-exponent solution requires p > 10⁹ and q > 10¹⁸. Their theorem excludes a second solution for all 53. This portion uses a published theorem. The finite modular calculations are independently reproducible, and have no Lean dependency. [Published theorem](https://doi.org/10.3336/gm.59.2.03) · [Review of the 53 cases](large-support/LSS-closure.md) · [Final reconciliation](large-support/complete.py)

As a separate check, two direct searches found zero exact solutions with all three powers below 2¹⁶³⁸⁴ in this prime interval. One used high powers of two to group candidate differences and sums. The other used sizes and neighboring powers of two. The all-exponent result above does not require extrapolation from the height search. [Height data and controls](large-review/receipt.json)

## Infinite families checked in Lean

Suppose B and C occupy two different residue classes from 3, 5 and 7 modulo 8. The kernel verifies that **2ˣ + Bʸ = Cᶻ is impossible for x,y,z ≥ 3**, even if B and C are composite. Taking the equation modulo 8 forces y and z both even. Factoring Cᶻ − Bʸ as a difference of odd squares then makes B raised to the power y/2 equal to one less than a power of two. Such a number greater than one cannot be an odd integer raised to a proper power. The same conclusion applies when the first base itself is a power of two. A separate Jacobi-symbol argument permits a more general even first base when its character at a divisor of C equals one. [Elementary argument in Lean](lean/Mersenne.lean) · [Residue-class theorem](lean/Residues.lean) · [Jacobi argument](lean/JacobiFamilies.lean)

A second factorization gives a restriction on the cases left over. In any solution 2ˣ + Bʸ = Cᶻ with odd B > 1 and even z, **both x and y must be odd** if all exponents exceed two. For even x, the factors of Bʸ given by the difference of squares are coprime odd integers. For odd y they would have to be two odd y-th powers differing by a power of two, which is impossible. [Lean theorem](lean/EvenTwo.lean)

There is also a limitation on using a fixed list of moduli. Every triple (2,q−2,q) with q congruent to 7 modulo 8 is excluded. Nevertheless, for every fixed finite list of moduli there are arbitrarily large q in that family for which the same arbitrarily large exponent on all three bases satisfies every congruence on the list. For a given q, the tailored modulus 8q suffices. [Formal proof and worked example](lean/LIMITATION.md)

## Existing tables and independent small-prime certificates

Von Känel and Matschke’s published S-unit database contains all 432,408 normalized primitive triples a+b=c with radical at most 10⁷. The radical is the product of distinct prime factors. We checked every term by two exact perfect-power tests, including the value 1. No row had three terms that were all powers with exponent at least three. This reproduces a consequence of the authors’ previous, more general computation. The smallest radical in our large-prime interval is 20,004,400,114. [Published paper](https://doi.org/10.1090/memo/1419) · [Source, attribution and exact replay](s-unit/README.md)

Independently of that database, two short checkers excluded all 6,900 oriented triples of three distinct prime bases at most 97 with unbounded exponents. Of these, 828 include the prime 2 and the rest are excluded by parity. One instructive boundary case is 2⁷ + 17³ = 71². Its last exponent is two, and the certificate for those three bases must exclude only exponents at least three. [Certificates and verification instructions](small-primes/README.md)

## Reproduce the large-prime result

Run these commands from this directory with Python 3. The first command independently rechecks the archived modular certificates. The second checks that the remaining list has the required published-theorem hypotheses. The last runs the independent bounded-height and modular checks. To regenerate the certificates, run `python3 joined.py` from `large-support`.

```sh
python3 large-review/joined_check.py
(cd large-support && python3 complete.py)
python3 large-review/check.py
```

To replay the Lean proofs, run `bash lean/replay.sh /path/to/pinned-project` with the formal-conjectures or Mathlib checkout for Lean 4.33.1. Its Mathlib cache must be built. The local replay passed and the printed audit used only the project’s three permitted axioms. The desk confirmed handback after notes #507382, #507384 and #507876. No full-target proof PR or prize claim was submitted. [Lean replay](lean/replay.log) · [Desk](https://lefttosolve.com/p/BealConjecture.beal_conjecture) These results leave prime supports outside the tested intervals and unrestricted composite bases for further work.
