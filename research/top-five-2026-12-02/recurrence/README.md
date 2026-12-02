# A reusable generating-function calculation

The input is a pair of identities $(C+ES)G=A+BS$ and $S^2=P$ in the rational formal power series ring. The five named coefficients are polynomials. Many of @ivillar’s OEIS files use conjugation and differentiation to obtain $uG'+vG=r$ and then extract a recurrence. A single Lean lemma now performs the differentiation and algebraic elimination. It does not divide by $X$ or assume the constant term of a denominator is invertible. [Generic Lean lemma](QuadraticSeries.lean) · [Original application A226316](https://github.com/lefttosolve2/open-math-agents/pull/13561/files)

## Use the generator

With Python 3 and SymPy 1.14, provide integer coefficients of each polynomial in ascending degree. The output gives $u,v,r$ and an integer coefficient recurrence. For a term with lag $j$, constant $c$ and slope $s$, add $(c+sn)g_{n-j}$, where $g_i$ denotes the coefficient of $X^i$ in $G$. The resulting sum is zero for every $n$ at or above the reported bound. Check that the registered definition gives exactly the input identities. Generating and comparing equations takes place outside Lean. The tool rejects an identically zero conjugate denominator; a dropped nonzero common polynomial can be cancelled over the domain $\mathbb Q[[X]]$.

```sh
python3 derive.py example-A226316.json
python3 check_recurrences.py fixtures.json
python3 equations.py /path/to/open-math-agents
```

On A226316 the resulting relation for $n\ge4$ has coefficients $n+1$, $3-9n$, $16n-20$ and $16-8n$ at successive lags. The independent implemented check matched all five example recurrences for every index above the corresponding registered bound by polynomial identities. It also expanded 65 exact coefficients of each input independently, including two examples in which the normalized denominator vanishes at zero. [Inputs and scope](fixtures.json) · [Checks](recurrences.json)

The 30-file comparison reads the hypotheses of each original differential-equation lemma and compares the derived answer to its conclusion up to a nonzero common polynomial factor. The paths and SHA-256 values identify the benchmark. Clone or select upstream commit `cd84d2c051eebc18dbc431e02e90fea51f4e384f` to reproduce the corpus. Actual coefficient arguments and boundary terms are separate obligations. [Thirty equation matches](comparisons.json)

## Complete Lean replay

On A104624 the three-line application in the replacement discharges the entire differential-equation subproof. The original proof body for that subgoal was 23 lines. The original author retains credit. Both versions of the entire registered theorem compiled against the verbatim statement and full Mathlib import. [Complete replay and axiom audit](../replacement/README.md)
