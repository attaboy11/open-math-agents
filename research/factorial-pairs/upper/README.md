# A108068 below 8193 factorial

For every integer $0≤n<8193!$, there are at most six ordered pairs of nonnegative indices $(i,j)$ for which $i!j!=n$. Exactly six occur at $6!,10!,24!,120!,720!,5040!$. The bound is strict at its upper endpoint. D. M. Kane proved that the limsup is six and conjectured the global maximum is six. Section 9 explains the difficulty in extracting a practical cutoff. Results here cover an explicit finite interval. [Kane’s paper](https://www.maths.tcd.ie/EMIS/journals/INTEGERS/papers/f2/f2.pdf) · [OEIS A108068](https://oeis.org/A108068) · [Registered upper bound](https://lefttosolve.com/p/oeis-a108068.R1.H2)

## Counting every possible representation

Since both factorials are positive, $i,j≤8192$ whenever $i!j!<8193!$. Reducing the products modulo $2^{61}-1$ puts all representations of a given $n$ in the same bucket. The largest bucket has six ordered pairs. Sorting 33,566,721 unordered products and giving unequal pairs weight two covers 67,125,249 ordered pairs. The fact that different integers can share a bucket only increases its count. A second implementation directly counted all ordered pairs using a different modulus, $2^{64}-59$. Both scans gave the same maximum. An independent exact-integer computation through $1000!$ found the first five maximizers. [First modular scan](scan.cpp) · [Results](limit8192.json) · [Independent methods](independent/README.md)

There are exactly six buckets of size six. Each of the six displayed inputs has six exact witnesses, and their residues are distinct. Those witnesses exhaust every bucket large enough to hold six equal products. For example, $10!=6!7!$ gives two ordered factorizations besides the four that use $0!$ or $1!$. For $k=t!$ with $3≤t≤7$, the further two arise from $k!=t!(k-1)!$. The witness check uses arbitrary-precision integers. [All six lists of witnesses](maximizers.py)

Use a C++17 compiler supporting unsigned 128-bit integers and Python 3.

```sh
c++ -std=c++17 -O3 scan.cpp -o /tmp/a108068-scan
/tmp/a108068-scan 8192 > /tmp/a108068-8192.json
diff -u limit8192.json /tmp/a108068-8192.json
python3 maximizers.py
```

## Kernel-checked interval

The separate theorem `FactorialMultiplicity.bound_below_100_factorial` proves the same upper bound for all $n<100!$ against the registered sequence definition. Its certificate checks all 10,000 ordered pairs, and Lean’s kernel used no axioms to evaluate it. The theorem relating that certificate to the registered definition uses `propext`, `Classical.choice` and `Quot.sound`. Compile the source with the registered statement module in the pinned project. The larger $8193!$ interval and its exact six maximizers are independently checked computations. [Standalone Lean proof](FactorialCap100.lean) · [Axiom audit](FactorialCap100.audit)
