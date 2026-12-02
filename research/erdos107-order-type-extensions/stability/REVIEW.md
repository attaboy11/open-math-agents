# Mathematical review

A second reader checked the clean binomial recurrence, its equality conditions, the forced adjacency of the exceptional pair, the singleton descent, and the last polygon built when the cap length is two. A direct integer example has exactly one exceptional triple for a consecutive tree in its specified projection, while every choice of root and signs for a clean tree has a discrepancy.

The following two scripts use only the Python standard library. The first enumerates 22,348 distinct signatures satisfying the four-point condition within one change of a clean tree through eight labels. The second checks 5,565,790 arithmetic states through $m=42$. These finite checks supplement the all-size argument in the paper. Run with assertions enabled. [Proof](OneException.md)

```sh
python3 audit_one_exception.py
python3 audit_capacity.py
python3 example.py
```
