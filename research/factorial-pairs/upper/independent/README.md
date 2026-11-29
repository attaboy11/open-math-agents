# Independent factorial multiplicity checks

For n < 8193!, any solution of i!j! = n has both indices at most 8192, since each factorial factor is at least 1. The program hashes every one of the 67,125,249 ordered index pairs with 0 ≤ i,j ≤ 8192 modulo 2^64−59. It partitions residues by their high byte and directly counts every entry in each partition. The maximum is six. All representations of an integer lie in one residue class, so six is an upper bound for the exact count throughout that range. A residue bucket may combine distinct integer products. [Captured modular counts](residue-8192.txt)

The separate Python computation uses exact integer products. It merges sorted rows (i,j) for j ≥ i and counts each off-diagonal pair twice. Up to and including 1000! it found exactly five integers with six representations, namely 6!, 10!, 24!, 120! and 720!. [Captured exact counts](exact-1000.txt)

To reproduce both checks from this directory:

```sh
g++ -O3 -std=c++20 residue_buckets.cpp -o /tmp/factorial-residue-buckets
/tmp/factorial-residue-buckets 8192
python3 exact_products.py 1000
```

The C++ check ran in under four seconds in the review environment, with a peak resident set of 532,736 KiB. A direct Python check of ordered pairs gave the same modular histograms for index bounds 0, 1, 2, 12, 37 and 128. The original implementation used modulus 2^61−1 and sorted weighted unordered pairs. Its histogram at bound 8192 also agrees. These finite computations leave the conjectured upper bound beyond this interval open.
