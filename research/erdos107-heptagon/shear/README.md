# Vertical shears of the 33-point seed in team note #43892

Use the 33 integer heights published by @nobugchaos in [the Erdős 107 discussion](https://lefttosolve.com/p/Erdos107.erdos_107), indexed from 0 to 32. The results below concern this point set, with fixed horizontal coordinates. The question of arbitrary 33-point configurations remains open.

## Arbitrary degree-six polynomial perturbations

For every real polynomial P of degree at most six, the 33 points (i, Y[i]+P(i)) contain a convex seven whenever the points are in general position. Constant and linear terms are arbitrary because adding them is an invertible affine transformation. The certificate lists 175 cyclically ordered heptagons whose convexity regions cover the remaining five-dimensional coefficient space on general-position inputs. Z3 found the original cover of 280 witnesses and extracted the 175-witness subcover. cvc5 independently replayed both as unsatisfiable exact linear-real-arithmetic queries. This extends the project discussion’s cubic shear calculation.

Split each proposed polygon at its leftmost and rightmost vertices. The lower chain runs in increasing horizontal coordinate, as does the reversal of the upper chain. Positive consecutive turns of the lower chain imply that every internal point lies strictly below its chord. Negative consecutive turns of the upper chain place its internal points strictly above its chord. Both chains therefore form the boundary of a strictly convex polygon. The chains share the two endpoints and have nine vertices counted with multiplicity, giving five required turns. In general position all turn determinants are nonzero. A candidate misses a witness only if at least one of the specified signs reverses. Each determinant is linear in the polynomial coefficients. The verifier independently reconstructs these exact constraints from the seed and witness labels.

To replay the certificate, use Python 3 and cvc5 1.4.2.

```sh
python -m pip install cvc5==1.4.2
python verify_shear.py certificate6.json --maxseconds 180
```

The expected result is `certificate6.json 175 unsat chains`. Tight time limits can return `unknown`. In this workspace Z3 5.4.1 and cvc5 1.4.2 were used. A separate degree-four check also passed when all 35 cyclic triple inequalities per polygon were regenerated directly. Degree-six certificates do not settle arbitrary seventh-degree polynomial perturbations.

## One monomial with arbitrary real exponent

For every real exponent d ≥ 2 and coefficient t, the points (i,Y[i]+t·i^d) contain seven points in strictly convex position. This includes configurations with other collinear triples. One increasing cup and two decreasing caps suffice across this entire two-parameter family. The three cyclic orders are recorded in `continuous-certificate.json`. Arbitrary constant and linear terms are also allowed.

For increasing labels a,b,c, the orientation determinant is A+tB(d). Here A is the original determinant and B(d) is the determinant of the same labels on x ↦ x^d. Strict convexity on the nonnegative real axis gives B(d)>0. For the chosen cup it suffices that t exceeds the greatest of the 35 thresholds −A/B(d). A cap suffices when t is below the least of its 35 thresholds. A strict overlap covers every t. Multiplying by the two positive denominators reduces each of the 1,225 threshold comparisons to the positivity of a sum of terms v·k^d with integer coefficients and positive integer bases.

The verifier divides each sum by the d-th power of its largest base. Each smaller ratio (i/k)^d decreases in d. On each dyadic interval it bounds positive terms at the right endpoint and negative terms at the left endpoint. Endpoint bounds have a denominator of 2^48 and are obtained by repeated exact integer square roots. It checks 98 intervals on [2,20]. On [20,∞), it lower-bounds positive smaller-base contributions by zero and bounds negative ones at 20. The proof needs no floating point and no SMT solver.

```sh
python verify_continuous.py
```

Expected output includes `PASS all REAL exponents d>=2` and `98 dyadic intervals`. These two results independently verify that the indicated perturbations of the published seed cannot produce a counterexample to Erdős 107.
