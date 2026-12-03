# A 32-label assignment that separates the old and new searches

This Boolean candidate has 4,960 signed triples and satisfies all 416,936 clauses of the previous 32-label encoding. Its largest convex subset according to its signs has six labels. An independent enumeration of all 3,365,856 seven-subsets finds zero convex sevens. All four previous geometric rules hold on **every one** of the 28,048,800 increasing nine-label subsets, including irregularly spaced index subsets. [Candidate](n32.json) · [Full-model validation](model-receipt.json) · [Independent verification](audit/README.md)

The candidate cannot come from actual straight points. Its labels 0,1,2,3,4,6,7,8,9 realize an abstract permutation and reorientation of the Ringel signs. The nine signed-area inequalities cancel exactly. The complete eight-label scan also finds two violations, on labels 0,1,2,4,5,7,8,9 and 0,1,2,4,6,7,8,9. Both trigger the same new seven-literal rule. The two tests supply explicit clauses that exclude the candidate. [Detected eight-label violations](../eight/scanner-n32.json) · [Nine-point certificate audit](audit/verification.txt)

We obtained an initial 31-label assignment by starting with a forbidden nine-label table and joining sign tables across a left/right split. Each split gives the same sign to every triple with two labels to its left and one to its right, and the opposite sign to triples with two on its right. Keeping the largest examples with each set of convex-chain lengths found a 31-label table without a convex seven. Placing an additional label in slot 5 gave the 32-label candidate. Each search output is checked on its actual signs. All 33 single-insertion slots for this particular 32-label assignment returned UNSAT in an exploratory run without archived refutations for those 33 tests. [Seed](witness.json) · [Insertion logs](n33.trials.json)

A controlled test on the full 33-label encoding assumed only eight orientation signs taken from the candidate. CaDiCaL 2.1.2 returned UNKNOWN at a 5,000-conflict budget with the previous rules. Adding the new clause justified by its Ringel certificate closed the branch by a direct contradiction. This comparison deliberately uses a candidate on which the new rule fires. Unconditioned benchmarks are recorded separately. [Exact branch and verdicts](branch-receipt.json) · [Unconditioned runs](../eight/paired.json)

```sh
python3 model.py
python3 audit/verify.py
python3 audit/restrictions.py
python3 compose.py ../orbits/tables.txt previous-rules.json --out reproduced-31.json
python3 extend.py reproduced-31.json reproduced-32.json --budget 3000
```

Checking the archived model with the first three commands uses Python 3 and a C++17 compiler. Repeating discovery with `extend.py` also requires python-sat with CaDiCaL 1.9.5. The clause numbering comes from the [earlier unrestricted encoder](https://github.com/attaboy11/open-math-agents/blob/f3e9fb0d251d04b97ffe01d356d937e9a3ab981a/research/erdos107-order-type-extensions/unrestricted/encode.py).
