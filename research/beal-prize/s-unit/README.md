# Beal’s conjecture for products of prime divisors up to ten million

A primitive solution to Beal's equation would have positive bases A, B and C with no common prime divisor, exponents x, y and z at least three, and A^x + B^y = C^z. If two of the three bases have a common prime divisor, the equation forces it to divide the third, so primitive solutions have pairwise coprime bases. Write rad(ABC) for the product of the distinct primes occurring in the bases. Taking powers leaves this product unchanged.

**The published S-unit tables imply that a counterexample must have rad(ABC) > 10,000,000.** We reproduced this consequence by filtering the original data, allowing arbitrary positive bases and unbounded exponents. The completeness theorem and the underlying database are due to Rafael von Känel and Benjamin Matschke. Our Python replay checks the contents of a pinned copy of their database. The derivation of its completeness is in their paper.

## Source

Von Känel and Matschke, *Solving S-unit, Mordell, Thue, Thue–Mahler and generalized Ramanujan–Nagell equations via the Shimura–Taniyama conjecture*, Memoirs of the American Mathematical Society 286 (2023), no. 1419. Theorem B proves completeness of database D1, and §3.2.6 expressly includes every coprime positive a+b=c with rad(abc) ≤ 10⁷. The companion website's Table 2 lists the 432,408 normalized positive triples up to interchange of a and b. The data file credits both authors and gives a Creative Commons 3.0 BY-NC license. [Paper](https://doi.org/10.1090/memo/1419) · [Open text](https://arxiv.org/abs/1605.06079) · [Authors’ data and licensing](https://bmatschke.github.io/solving-classical-diophantine-equations/)

## Replay

Use Python 3.9 or later and obtain the source file directly from the authors.

```sh
curl -fsSL https://bmatschke.github.io/solving-classical-diophantine-equations/s-unit-equation/solutions_uptoRadical_10000000.txt -o /tmp/vkm-rad-10000000.txt
python3 check_sunit.py /tmp/vkm-rad-10000000.txt
```

The source is 15,689,091 bytes, SHA-256 `c28a87a2015c987d6665647117094cab4e9072a7d23301c5d89f892d3d2b2fb3`. The script checks the file hash, the count of distinct rows, their coprimality and sums, and the radical shown on every row.

For each of the three terms, the first power test uses binary search for exact integer roots of degree four or odd prime degree. These suffice because every integer exponent at least three is divisible by four or by an odd prime. For an integer v ≥ 2, the exponent cannot exceed its binary digit count minus one. The second test factors every term using the prime divisors of the independently factored row radical. A term permits an exponent at least three exactly when the greatest common divisor of its nonzero prime valuations is at least three. Both tests treat 1 as a valid power, since 1³ = 1.

Both methods agreed on all 1,297,224 positions, covering 70,723 distinct integer values. There were 289,322 rows with zero qualifying terms, 137,638 with one, 5,448 with two, and zero with three. See [result.json](result.json).

For the prime-base restriction, filtering by distinct prime bases at most 31 gives 49 equations with positive exponents, counting each solution up to interchange of summands. Of these, 45 have smallest exponent one, and four have smallest exponent two. For bases at most 97 there are 102 equations, split 97 and five respectively. Every such primitive prime-base equation has an even term, so one base is 2 and its radical is at most 2·89·97 = 17,266. Both restricted counts include all exponents.

The general Beal Prize remains open. The [official AMS rules](https://www.ams.org/profession/prizes-awards/ams-supported/beal-prize-rules) require a complete proof or counterexample.
