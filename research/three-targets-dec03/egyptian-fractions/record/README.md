# An exact certificate minimum for 363652249

The cost is the product c²d in the two certificate alternatives defined in the accompanying normalization theorem. At cost 54, choose c = 3, d = 6 and a = 1. The divisor is 71 and 3p + 1 equals 71 × 15365588.

Suppose c²d < 54. Positivity gives 1 ≤ c ≤ 7 and 1 ≤ d ≤ 53, leaving 78 possible pairs. Normalization's factor-pair equivalence turns the first certificate into uv = 4c²dp + 1 with u and v both congruent to −1 modulo 4cd. Order the factors so that u is the smaller one. Then u ≤ √(4c²dp + 1), and writing u = 4cda − 1 bounds a by (⌊√(4c²dp + 1)⌋ + 1)/(4cd). The Lean calculation checks 269687 candidate indices over all pairs, including zero. The second alternative requires s to divide 4c²d + 1, so a direct search through that integer suffices. There are 8900 candidate indices over all pairs, including zero.

The independent Python search at ../egypt-xor/record.py instead enumerates all divisors and loops over costs. It finds two first-alternative witnesses at cost 54, with a = 1 and a = 15365588.

The source depends on ../fractions/Normalization.lean. Run ./replay.py from the pinned Lean 4.33.1 / Mathlib workspace. The modules Cases0 through Cases7 group the finite checks to bound peak kernel memory. Their partition and the complete list of admissible pairs are produced by generate.py. Record.lean proves that each admissible pair appears in that list using the kernel. Coverage of the parameter range is independent of trusting the generator.

PrimeScope.lean also checks primality, both required congruences, and every divisor restriction in the registered residual case for this p. Its calculation bounds the smaller divisor by the integer square root and tests both members of each factor pair. Minimum54.lean packages all verification and the combined theorem into a single source file importing Normalization.lean. Generate it with python combine.py.

For the single-file version, compile Minimum54.lean after compiling the normalization theorem in the algebra directory, or run the replay below. The combined theorem is EgyptianCertificates.Record.minimum54. It establishes primality and every residual input restriction together with a witness at cost 54 and impossibility at every smaller cost. The result is pointwise at p = 363652249.

On the pinned Lean 4.33.1 toolchain with the project Mathlib in LEAN_PATH, run `python3 replay.py`. It first rebuilds the normalization dependency, then builds the eight finite case modules and both conclusions. [Normalization](../algebra/Normalization.lean)
