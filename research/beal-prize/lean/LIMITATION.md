# An infinite Beal base family that defeats any fixed finite list of moduli

For every integer $q\equiv7\pmod8$, $q\ge7$, there is no solution to $2^x+(q-2)^y=q^z$ with $x,y,z\ge3$. Yet for **every finite list of positive moduli** and every lower threshold, some member of this excluded family admits one common exponent above the threshold that satisfies all the listed congruences. The order of the quantifiers matters. Once q is fixed, the modulus 8q certifies exclusion. [Family theorem](ResidueFamily.lean) · [Finite-list limitation](FixedMenu.lean)

## Why each base triple is excluded

The bases $2,q-2,q$ are pairwise coprime. The last two are odd, and their gcd divides their difference 2. Modulo 8 the equation would give $5^y\equiv7^z$. Powers of 5 have residues 1 and 5, and powers of 7 have residues 1 and 7. Hence y and z are even. Modulo q the same equation would give $2^x\equiv-2^y$. The Jacobi symbols $(2/q)=1$ and $(-1/q)=-1$ give opposite characters on the two sides. The supplementary laws hold for odd composite q as well. The formal theorem assumes only $x\ge3$ and $z>0$. [Lean source](ResidueFamily.lean)

There is a short elementary subfamily. If q is also divisible by 7, powers of 2 modulo 7 are 1, 2 or 4, whereas their negatives are 6, 5 or 3. This covers every $q=56t+7$, including the triple (2,5,7). At those bases, (3,4,4) is a witness modulo 8 and (3,3,3) is a witness modulo 7. No exponent triple satisfies both. [Independent verifier](check_residues.py)

## Why fixed squarefree tests always pass for additive triples

Choose an exponent E greater than the desired threshold and congruent to 1 modulo $p-1$ for every prime in the tested squarefree moduli. For every base a and tested prime p, Fermat's little theorem gives $a^E\equiv a\pmod p$ when $p\nmid a$. When $p\mid a$, both sides vanish. The Chinese remainder theorem transfers the result to all squarefree moduli in the test simultaneously. Consequently every additive triple (a,b,a+b) has one arbitrarily large E satisfying $a^E+b^E\equiv(a+b)^E$ at all of them. This includes each fixed triple (2,q−2,q). [Lean theorem for all squarefree moduli below any bound](SquarefreeLimit.lean)

## Why no fixed list of moduli settles the whole family

Take M to be a positive common multiple of the moduli to test and write $M=2^k m$ with m odd. For a specified threshold T, choose

$$
q=2+(5+8T)m^2,\qquad E=\varphi$2^k$(k+T+3).
$$

Both q and E exceed T, and $q\equiv7\pmod8$ because the square of an odd integer is 1 modulo 8. Modulo m, $q-2\equiv0$ and $q\equiv2$. Modulo $2^k$, $2^E\equiv0$ and the two odd bases $q-2,q$ both have E-th power congruent to 1. These two compatible congruences give $2^E+(q-2)^E\equiv q^E\pmod M$. This includes k = 0 and m = 1. [Kernel proof and all-moduli-through-K corollary](FixedMenu.lean)

For example, M = 840, q = 55,127 and E = 24 pass every positive modulus through 8. The three powers modulo 840 are 736, 105 and 1, in order. They satisfy 736 + 105 ≡ 1. The preceding family theorem still excludes every eligible integer exponent triple for these bases.

## Replaying a finite certificate

Run `python3 check_residues.py 2 5 7 8 7`. For each base the checker lists successive powers beginning at exponent 3 and stops at the first repeated residue. Multiplication by the base is deterministic, so this includes all later residues along with any nonperiodic prefix. For example the powers of 2 modulo 32 starting at exponent 3 have residues 8, 16 and then 0 forever. Omitting those first two values could give an invalid exclusion. The checker uses the least common multiple of the supplied moduli, preserving the same exponent across all tests.

Running `python3 check_residues.py` verifies complete-orbit enumeration, tests 16 family members including composite denominators, and confirms that the control equation $3^3+6^3=3^5$ survives all 256 moduli through 256. This control shares a prime factor, as required by Beal's conjecture. These results concern a specific infinite family and the limits of an approach to the general conjecture. [Replayer](check_residues.py) · [Lean check receipts](verified.json)
