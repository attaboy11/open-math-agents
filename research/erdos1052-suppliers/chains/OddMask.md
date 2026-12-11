# Odd-lag growth obstruction

Use the notation of variation.md. Let Aᵢ be the set of positive cumulative shifts on chain i. For each T choose arbitrary positive odd integers Lᵢ, which may vary with T. Let Bᵢ count the symmetric difference of Aᵢ and Aᵢ+Lᵢ within [1,T]. Then

    T−∑ Lᵢ ≤ D ∏ᵢ (2Pᵢ(0)+Bᵢ+2).

Replace Xᵢ by Yᵢ=(1−2^(−Lᵢ))Xᵢ. The two truncated power series cancel on the overlap within [1,T], leaving Bᵢ binary terms, two constant terms of sizes Pᵢ(0) and Pᵢ(0)2^(−Lᵢ), and an error of absolute size at most 2·2^(−T) from the two tails. By the variation estimate, multiplication by Yᵢ therefore increases V(T,·) by a factor at most 2Pᵢ(0)+Bᵢ+2. For each k ≥ ∑ Lᵢ, the product 2ᵏ∏Yᵢ is a rational with denominator D and numerator a nonnegative power of two times ∏(2^Lᵢ−1). The numerator is nonzero modulo three since every Lᵢ is odd. Thus each of these shifts contributes at least 1/D to the variation of the product. Combining the bounds proves the assertion.

For Lᵢ=1 this counts runs of consecutive cumulative shifts instead of their lengths. More generally no family of masks with ∑ Lᵢ ≤ T/2 and ∏(1+Bᵢ)=o(T) can occur along an unbounded sequence of T. This is unformalized and does not settle H3.
