# How much of a power can one successor supply?

[Affine paths](Affine.lean) · [Half-exponent bounds](Half.lean) · [Independent review](../branch/REVIEW-AFFINE.md)

Let S satisfy the H3 identity at e = 2m and a = 2n+1, where m,n ≥ 2. Split S using the source factors 1+2ᵃ and 1+3ᵉ into disjoint packets T and U by the earlier Packet.split argument. The following holds simultaneously.

* Each p in T satisfies 2^(n+1) ∤ p+1.
* Each p in U satisfies 3^m ∤ p+1.

The source matters. A large supplier of three outside U need not obey the second inequality. The result applies at any depth in each packet. Rodionov's [supplier argument](https://www.alphaxiv.org/abs/2611.unitary-perfect-number-exponent-bounds.pdf) suggests looking at the complementary divisor at a root. Here following all ancestors gives the corresponding estimate for every descendant.

## Proof

For packet source X and every vertex p write

    X = A(p−1) + D,    1 ≤ D ≤ A.

For a root take A = D = X/p. If a parent q has q+1 = lp, then l is even. Passing from q to p changes A to lA and D to D+(l−2)A. This proves the inequalities, and if A is odd then D=A. If D=2 at any vertex then A is a power of two, since the last multiplier has to be two and the same equality holds at its parent.

Suppose X = 1+ML and p+1 = Mc. Then

    M(Ac−L) = 2A+1−D,    A+1 ≤ 2A+1−D ≤ 2A.

In the binary case M=2N, L=N, N=2ⁿ≥4. If Ac≥N+2, then (2N−2)Ac≤2N², impossible. Thus Ac=N+1. Since A≥N, one has c=1 and A=N+1 odd. This forces D=A, whereas the equation gives D=3.

In the ternary case M=L=3ᵐ≥9 and c is even. If Ac≥M+2, then (M−1)Ac≤M², impossible. Hence Ac=M+1. As 2A≥M and c≥2 is even, c=2, A=(M+1)/2 and D=2. This forces A to be a power of two exceeding four, contradicting 3ᵐ+1 ≢ 0 modulo eight.

The integrated Lean check includes UnitaryCore.Packet.affine, UnitaryCore.Packet.binary_half, UnitaryCore.Packet.ternary_half and UnitaryCore.Forest.simultaneous_half. The [precision argument](../branch/PRECISION.md) strengthens the binary bound by keeping track of all multipliers.
