# Independent replay of the supplier extensions

These are separate Python implementations of the extensions after the small-supplier classifications. They consume the same starting data. The exponent exclusion certificates, forced-prime collision at 27, ternary half bound, and small-prefix classifications remain prerequisites. No full H3 conclusion follows from these checks.

The programs use Python integers, an uncancelled prefix product, recursive subset enumeration without bit masks, and all binary powers in each interval followed by a residue test. A Fermat failure proves compositeness. Passing values enter the search even if composite. All candidates exceed 31, so each base is smaller than every tested prime. The equivalent C++ check additionally checks for small prime factors before Fermat testing. The programs reject runs with Python assertion checking disabled.

## High 2-adic order of e

With k = v₂(e) ≥ 12 and at most five suppliers, pick a prime q₀ congruent to two modulo three dividing 3^(2^k)+1. Such a prime exists since the odd half is two modulo three. The order of three modulo it is 2^(k+1), so q₀ ≡ 1 modulo 8192. Its unique occurrence is in the ternary source. Its successor has ternary valuation less than e/2 by the ternary half bound. Thus another supplier has ternary valuation at least (e/2−3)/4, giving a prime above 2^110 for e ≥ 764. There are two distinct reserved suppliers above 8192, and the largest supplier overall has ternary valuation at least (e−3)/5. This suffices for mode 0 of the small-prefix search, including if q₀ itself is largest.

The two starting prefixes follow from mode 0. Once they have been selected, only q₀ can be a future supplier below 2^110. To include a candidate q₀, the Python code tests divisibility of q₀−1 by each successive 2^(k+1) starting with k=12, and explicitly checks 3^(2^k) modulo q₀. Its successor has a single factor of two and at least one factor of three. The prime itself cannot enter the frontier since its source occurrence is known.

## Low 2-adic order of e

For k=1 and k=2 the starting data are all the rows in seeds1 and seeds2 produced by the small-prefix calculation with five ordinary slots and one reserved supplier. The search omits 5 and 41, respectively, from the initial frontier. A prime p occurring in a seed is already spent by an included successor exactly when p divides the numerator of the uncancelled product. All ordinary suppliers have been used, and the reserved supplier is above 2^116. Thus only nonsuppliers can be entered below that cutoff.

## Boundary checks and reproduction

For each node let the prefix abundance divided by two be num/den. The actual deficit δ=(den−num)/den strictly exceeds 1/(z+1) for a new prime z. If δ>0, the next candidate successor z+1 is therefore at least floor(den/(den−num))+1 and at least two above the last processed prime or integer cutoff. The upper bound uses 2 per remaining frontier path, at most 4 for two supplier paths, at most 8/3 for Mersenne paths, and less than 1 for the two original source corrections, all in units of the reciprocal of the minimum of z+1 and the cap. In the absence of any further vertex use the reciprocal of the cap. In particular, an upper endpoint strictly below the cap precludes every completion that never adds a vertex below that cap. The Python scripts explicitly assert that every computed upper endpoint is strictly below the cap.

Run `python3 prefix_check.py`, then `python3 multi_check.py` from the directory containing seeds1 and seeds2, or supply their common directory as the sole argument to the second script. The checked values are in [prefix_check.txt](prefix_check.txt) and [multi_check.txt](multi_check.txt).
