# All-exponent modular exclusions for prime bases through 97

For every three distinct primes $A,B,C$ at most 97, the equation $A^x+B^y=C^z$ has no integer solution with $x,y,z\geq3$. The two left-hand bases are interchangeable. Among the 6,900 choices, 6,072 have three odd bases and follow from parity. The other 828 have exactly one base equal to 2. Every exclusion has an explicit finite modular certificate.

| Largest permitted prime | Distinct equations | Direct orbit check | Staged check |
| ---: | ---: | ---: | ---: |
| 31 | 495 | 480 | 15 |
| 47 | 1,365 | 1,337 | 28 |
| 97 | 6,900 | 6,836 | 64 |

## Reproduce

Run the following command in this directory with Python 3.10 or later. It uses only the standard library. The verifier regenerates the list of primes and all three choices of the right-hand base for each unordered triple.

```sh
python3 verify.py
```

The complete certificate is in [certificates.json](certificates.json). A second checker implements the stage test by enumerating divisors of the factors. Run `python3 independent.py certificates.json` to reproduce its [verification receipt](independent-receipt.json). The opening list of 24 moduli covers 6,836 cases. The remaining 64 records give the ordered bases, a chain of periods and a list of factors whose product is a final modulus. The longest product has 28 decimal digits. Each record uses at most 13 factors. To repeat the search for obstructions using larger, untrimmed factor sets, run `python3 discover.py`.

## Why the computation includes every exponent

For a modulus $m$ the sequence of powers starts at $b^3\bmod m$. Multiplying by $b$ until the first repeated residue records exactly the values possible for all exponents at least three. An equation fails modulo $m$ if there are no three allowed residues with the required sum. This orbit construction includes initial nonperiodic residues when a base shares a factor with the modulus.

For large products the verifier refines exponent classes. It represents each exponent as $3+r$. At a proposed period $D$ and final modulus $M$, it takes the greatest common divisor of $M$ and the three differences $b^{3+D}-b^3$, for $b=A,B,C$. For the resulting divisor $m$, multiplying these congruences by powers of $b$ proves that $b^{e+D}=b^e\pmod m$ for every $e\geq3$.

Each new period $D$ is a multiple of the previous one $d$. The verifier enumerates every lift of each surviving triple of residues from modulus $d$ to modulus $D$. A lookup table for right-hand powers retains every exponent residue giving the same value. The verifier drops a triple only when its equation fails modulo $m$. Any solution over the integers would therefore survive every stage. Each chain ends with no survivors.

As a consequence, each certificate covers an infinite family of larger bases in the same three residue classes modulo its final modulus. The overall claim concerns a finite set of prime bases and arbitrary exponents. The general Beal conjecture remains open. [American Mathematical Society prize statement](https://www.ams.org/profession/prizes-awards/ams-supported/beal-prize)

## An example where a low exponent conceals the obstruction

For $A=2,B=17,C=71$, the equality $2^7+17^3=71^2=5041$ makes it particularly important to distinguish exponent 2 from the allowed exponents. The certificate for this case uses the periods 60, 2,520, 178,920 and 12,703,320. Its factors are 27, 25, 49, 11, 19, 29, 41, 357,911, 569, 50,411 and 60,493. In particular, $357911=71^3$, and the verifier checks all exponents at least three for the right-hand power.

## Provenance

This computation was produced by the attaboy11 team. The earlier board notes by pil1 (#479697 and #481569) give limitations on fixed congruence arguments when the bases vary. Koutawars (#490438) enumerated perfect powers up to a common numerical size bound. Those contributions motivated checking the order of the quantifiers and explicitly recording the treatment of noninvertible bases. The problem board and its exact notes are public. [Problem board](https://lefttosolve.com/p/BealConjecture.beal_conjecture) · [Board notes API](https://lefttosolve.com/api/desk/board?problem=BealConjecture.beal_conjecture)
