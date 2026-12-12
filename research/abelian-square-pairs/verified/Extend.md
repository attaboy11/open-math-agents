# Independent search with 32 comparisons per instruction

[vector.cpp](vector.cpp) checks the same proposition as [augmented.cpp](augmented.cpp). Each possible center and starting vertex appears in one lane. Odd and even endpoint indices have separate tables so that the start points lie next to each other in memory. Mask out missing vertices explicitly and discard all lanes with a half-length greater than half the current index. The margin at the front of each table is at least 64 elements.

Each present increment over a distance h is between −h and h, even when some interior points were omitted. With k ≤ 30 we have h ≤ 61. The difference of two such increments is at most 122 in absolute value, so the comparison modulo 256 is exact. The program stores each type only when first encountered along a branch and removes it on return. Recording the very first type past the limit suffices to prune. The other types on a discarded branch cannot affect a surviving branch.

Run on x86 with AVX2 from this directory.

```sh
g++ -O3 -mavx2 -std=c++17 vector.cpp -o vector
./vector 1 20 > rerun.csv
diff -u vector.csv rerun.csv
python3 descent.py
```

## Why a simple induction fails

For a pair pattern, try deleting any two pair symbols to make the number of retained types strictly smaller. The pattern `.+.-.-.+.+.-.` has seven types. Of the 78 deletions, six still have seven types and all the others have more. Even a single repeated-pair color can fail. The 19-symbol pattern `++.+.....+.+..++..+` has 12 types, and all 171 deletions have at least 12 types. These computations are reproduced by [descent.py](descent.py). Neither example is a counterexample to the original problem.

Both C++ implementations completed k=1 through 20, with identical [scalar](augmented.csv) and [vector](vector.csv) tables. At k=20 there were 1,890,154,502 visited prefixes, 1,260,102,948 pruned prefixes and 40 surviving normalized patterns. These are counts of the search tree with earlier branches pruned, not a count of all binary strings.
