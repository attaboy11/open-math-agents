# Second implementation of mode 3

The first search used [extra.cpp](extra.cpp) and [case3.cpp](case3.cpp), with GMP for candidate generation, explicit successive powers of three, and separate free masks. The consolidated [tail.cpp](../tail.cpp) uses bounded unsigned integers for candidate generation and a table of residues. Both use the same mathematical reduction and Fermat screens. An [independent review](TAIL-REVIEW.md) and a different [Python enumeration](sample.py) checked the argument, all prefix denominators and fifteen sample subtrees.

Generate seeds3 using [suppliers.py](../suppliers.py) in the parent directory. From this directory run

    python3 -B partition.py
    g++ -O3 -std=c++17 extra.cpp -lgmpxx -lgmp -o extra
    g++ -O3 -std=c++17 case3.cpp -lgmpxx -lgmp -o case3
    python3 -B sample.py > sample.log
    diff sample.txt sample.log
    head -75 three | ./extra 110 3 > first75
    tail -2 three | ./extra 110 3 > last2
    ./case3 110 3 <four > four.log

Each output starts with a status row. Require the exact row counts, zero alive, zero rare, and a successful exit. CPU seconds are machine-dependent. The first time-limited trial on all 77 rows stopped during row 76. Both partitions subsequently completed from scratch.

| Input | Rows | Recursive calls | Candidate tests | Open states |
|---|---:|---:|---:|---:|
| Three ordinary suppliers, first 75 | 75 | 20,712,770 | 167,094,862 | 0 |
| Three ordinary suppliers, last two | 2 | 1,925,447 | 15,647,698 | 0 |
| Four ordinary suppliers | 2,145 | 32,329,925 | 256,084,985 | 0 |
| Total | 2,222 | 54,968,142 | 438,827,545 | 0 |

These totals match the [consolidated replay](../tail.txt). See [raw status and histograms](runs.txt).
