# The first even-popcount coefficient in one row of Pascal’s triangle

In row \(N=2^{2,421,838,985}\), the first binomial coefficient with an even number of binary ones is \(\binom{N}{28}\). Every earlier coefficient has an odd number of ones. In particular, testing columns 2 through 25 misses this row.

The row belongs to the registered A249609 step that asks for a witness at *every* \(t\equiv 8\pmod{90}\), with row exponent \(340200t+295385\). Taking \(t=7118=90\times79+8\) gives the exponent above. Column 28 supplies the requested witness at this value of \(t\). The universal step remains open. [Registered step](https://lefttosolve.com/p/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2) · [OEIS A249609](https://oeis.org/A249609)

| Columns \(k\) | Binary digit-sum parity of \(\binom{N}{k}\) |
| --- | --- |
| 0 and 1 | Odd. The coefficients are 1 and \(N\). |
| 2 through 27 | Odd in all 26 columns, by exact integer calculation. |
| 28 | Even, by two independent divisions in opposite directions. |

## Reproduce the calculation

On 64-bit Linux with a C++17 compiler and GMP development headers, run this command in this directory.

```sh
bash replay.sh
```

The script compiles both verifiers in a temporary directory and exits with an error on a mismatch. The complete per-column output is in [receipt.txt](receipt.txt). The calculation runs locally from the two source files.

## Computing the parity

Write \(a=2,421,838,985\) and \(P_k(X)=X(X-1)\cdots(X-k+1)\). Dividing \(P_k(2^a)\) by the odd part of \(k!\) gives \(2^{v_2(k!)}\binom{2^a}{k}\). Multiplication by a power of two leaves the number of binary ones unchanged.

The first verifier expands \(P_k\). Substitution of \(2^a\) turns its coefficients into base-\(2^a\) digits after carrying. A negative coefficient borrows from the next digit and acquires a long run of ones. A nonnegative coefficient has a long run of zeros. The verifier divides this stream from high bits to low bits, retaining the current remainder and the parity of the quotient bits. It checks that the final remainder is zero. The largest intermediate has roughly half a million bits even when the coefficient being tested has tens of billions. It also checks the method against GMP’s direct binomial function on 124 smaller inputs. [High-to-low verifier](check.cpp)

The second verifier recomputes the coefficients using unsigned Stirling numbers of the first kind. It reads the digits from low bits to high bits. For an input word \(w\) of width \(b\), an incoming multiplication carry \(c\) and the odd divisor \(d\), the quotient word is \((w-c)d^{-1}\bmod 2^b\). It checks that the final carry vanishes. This implementation compares 27 columns of a smaller row with GMP’s direct binomial function, then independently repeats the full-exponent checks at columns 26, 27 and 28. [Low-to-high verifier](check_reverse.cpp)

## Prior work

GitHub contributor connoranderson registered this residue class. PanPapag’s periodic-column argument and ZedingZhang’s binary folding certificates suggested looking for a short list of columns that covers the class. The calculation here evaluates the specific row at its full exponent by recovering quotient bits directly from the falling-factorial polynomial. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/17944) · [PanPapag’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/5614) · [ZedingZhang’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/8363)
