# Jagy’s universal quartic form

Will Jagy asked whether every positive integer is a value of a diagonal quartic form in sixteen integer variables. Write `S(w)=Σᵢ wᵢ⁴` with four coordinates and `F(w,x,y,z)=S(w)+5S(x)+25S(y)+125S(z)`. JeremyDevs formalized the statement. Integral universality remains open. [Jagy’s question](https://mathoverflow.net/questions/74932) · [Registry statement](https://github.com/lefttosolve2/open-math-agents/pull/31868)

## Every congruence is soluble

For **every positive integer modulus m** and **every target n**, there are integer coordinates satisfying `F(w,x,y,z) ≡ n (mod m)`. Lean proves the assertion with the quantifiers in that order. The coordinates can depend on the modulus.

For a prime p, each nonzero fourth power in the field with p elements has at most four fourth roots. Zero has one. If A is the set of fourth powers, then `4|A| ≥ p+3`. Two applications of the Cauchy–Davenport theorem give `A+A+A+A = ℤ/pℤ`. For odd p different from 5, set one weight-five coordinate to 1 and use the four weight-one coordinates to represent n−5 modulo p. The derivative in the fixed coordinate is 20, which is invertible modulo p. An explicit lifting calculation gives a solution modulo every power of p.

At 2, a finite check gives a representative of every class modulo 16 with one designated weight-one coordinate equal to 1. Varying this odd coordinate lifts the representation. At 5, each nonzero residue is a sum of one through four ones. Vary one of these coordinates to lift it. A multiple of 5 reduces to a smaller power of 5 by rotating the four blocks. The Chinese remainder theorem combines prime-power solutions coordinate by coordinate.

## The integer representations at n and 5n

Jagy observed that n is represented if and only if 5n is represented. Lean checks a **bijection of ordered, signed representations**. The forward map sends `(w,x,y,z)` to `(5z,w,x,y)`. If the form equals 5n, each of its first four coordinates is divisible by 5, since four fourth powers congruent to 0 or 1 modulo 5 can sum to 0 modulo 5 only if all four are 0. Dividing these coordinates by 5 gives the inverse. [Jagy’s observation](https://mathoverflow.net/questions/74932)

One counterexample n would produce at least k+1 distinct counterexamples through `5^k n`, for every k. Consequently, proving that every sufficiently large integer is represented would settle the full conjecture. A theorem allowing infinitely many exceptions of density zero leaves this question open.

## Rational representations of every positive integer

Fix a positive integer n. Introduce one denominator variable t and form the homogeneous diagonal quartic `Φ=F(w,x,y,z)−nt⁴` in **17 variables**. It fits Flores’s Theorem 1.2 with 17 unary summands, each having one ordinary quartic variable, and no weight-two variables. Thus `s₁=0` and `s₂=17>16`; the conditions on binary forms and weight-two coefficients are vacuous. [Flores, Theorem 1.2 and equation (1.3), pp. 2–3](https://danielfloresmath.github.io/Publications/Quantitative_Hasse_Principle_for_a_Certain_Family_of_Weighted_Quartic_Forms.pdf) · [Published article](https://doi.org/10.1112/mtk.12236)

At every prime p, the sets of tuples in the compact space `ℤₚ¹⁶` satisfying `F≡n (mod pᵉ)` are closed, nested, and nonempty by the modular theorem. A tuple in their intersection solves `F=n` over `ℤₚ`. Take `t=1`. The partial derivative `−4nt³` is nonzero in `ℚₚ`, even when p divides 4n. There is also a real solution at `t=1`, using the positive real fourth root of n in the first block and zeros elsewhere.

Flores’s asymptotic for this fixed form now has a positive leading constant. Its exponent is `17/4−1=13/4>0`, so it supplies a nonzero integer zero of Φ. Positive definiteness of F forces t≠0 at every such zero. Dividing the first sixteen coordinates by t represents n by F **over the rationals**. This proof uses the published analytic theorem outside Lean. For the integral conjecture the denominator must still be removed. Jagy’s rotation can remove powers of 5. The analytic theorem permits other prime factors in t. For a positive rational a/b, apply the integer-target result to a·b³ and divide each coordinate by b. Homogeneity gives a representation of a/b over the rationals.

## Exact counts at 5

Let Nₑ(n) count all ordered representation tuples modulo `5^e`, and set N₀(n)=1. For e≥1, the rotation proof gives `Nₑ(5n)=5¹² Nₑ₋₁(n)`. In the rotation, the first four coordinates at 5n are uniquely determined by the divided coordinates modulo `5^(e−1)`. Each of the other twelve coordinates has five possible lifts.

For a unit target with least positive residue r modulo 5, the exact count is `Nₑ(n)=C(4,r) 4^r 5¹² 5^(15(e−1))`. The unit positions at the first four coordinates are a set of size r. Each has four choices and the other twelve coordinates are unrestricted modulo 5. At each lifting step, fifteen coordinates have five unrestricted choices of next digit. The remaining unit coordinate has a unique choice by its invertible derivative. Normalizing by `5^(15e)` shows that every factor of 5 in a nonzero target multiplies the local density by 1/125. The counting identities are proved here in prose. A separate exact convolution checks all 780 residues across moduli 5, 25, 125 and 625.

## Exact finite interval

The bitset computation represents every integer in **[0, 100,000,000]**, including both endpoints. After the four blocks, the numbers of distinct values in that interval were respectively 2,655,705, 95,603,731, 99,358,160 and 100,000,001. The bit at position s is set exactly when a partial tuple realizes s. Adding a coordinate takes the union over all shifts by its nonnegative weighted fourth powers. Truncating above the bound is exact since all summands are nonnegative. An independent enumeration of unordered four-tuples within each block reproduced coverage through 4,000.

With a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1, run the Lean check from that checkout. The Python programs need Python 3.10 or newer and use the standard library. The interval check takes approximately 100 MB of memory on a 64-bit system.

```sh
lake env lean /path/to/Jagy.lean
python3 finite.py 100000000
python3 five_counts.py
```

The checked Lean theorems are `Jagy.all_moduli`, `Jagy.five_equiv`, `Jagy.universal_iff_eventual` and `Jagy.exceptions_card_ge`. Each audit reported only `propext`, `Classical.choice` and `Quot.sound`.
