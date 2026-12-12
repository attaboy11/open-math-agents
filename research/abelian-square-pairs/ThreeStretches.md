# One equal-pair color, up to three ordinary stretches

Use C for an ordinary pair 01 or 10, and D for a double of one fixed letter. The claim below applies regardless of the individual orientations of the C pairs. It covers an unbounded number of D pairs.

For a compressed word of length n, count signatures (x,t) of nonempty factors with 2x ordinary pairs and t double pairs. Require the midpoint to separate the first x ordinary pairs from the last x without splitting an ordinary pair. This makes the expanded factor an abelian square. Each half has x copies of the other letter, x+t copies of the repeated letter and length 2x+t. Consequently the signatures inject into the retained types.

The [six-run argument](search/SixRuns.md) covers all strings with at most three C stretches except those starting and ending with D and having exactly three C stretches. Here is a proof for those remaining words. The construction is a paper proof. [StretchArithmetic.lean](StretchArithmetic.lean) checks the three numerical inequalities.

## Seven alternating runs of blocks

Write the word as

    D^a C^b D^c C^d D^e C^f D^g

with all exponents positive. By reversal take c ≤ e. Put M = max(a,c,e,g) and write B ≥ L ≥ S for the three numbers b,d,f in decreasing order. I claim that at least n/2 distinct signatures occur.

There are M pure D signatures and floor(B/2) pure C signatures. Obtain L mixed signatures, one for each x from 1 to L, as follows. Put r = min(b,d), s = min(d,f).

* For x ≤ r use C^x D^c C^x. For r < x ≤ s use C^x D^e C^x.
* The uncovered values occur only when d < min(b,f), and then d < x ≤ min(b,f). Use C^(x−d) D^c C^d D^e C^x. There are x ordinary pairs before the D^e gap. The midpoint lies in that closed gap because c ≤ e.

Further signatures at x = r arise by extending the first construction at the shorter ordinary run with p adjacent D pairs, where 1 ≤ p ≤ min(a,c). If b ≤ d extend on the left from D^a. Otherwise extend on the right from D^e. The center remains in D^c as p ≤ c. At x = s the same construction around D^e gives up to min(c,g) extra signatures by extending into D^c or D^g. These have counts e+p, larger than either possible baseline count at s. Use the larger of the two sets of extras, totaling U = min(c,max(a,g)).

It suffices to obtain j extra signatures with

    2M + 2j ≥ a+c+e+g,

with strict inequality if S = L. Indeed twice the total count is at least 2M + B − 1 + 2L + 2j, and n = a+c+e+g+B+L+S.

### When d < f

Take x = min(b+d,f) > d. Use the factor C^(x−d) D^c C^d D^e C^x. Append p double pairs on the right if x=f, and otherwise prepend p on the left since x−d=b. This works for every p from 0 through V = min(a,g,e−c). The midpoint stays within D^e because the imbalance outside that gap is at most c+p ≤ e.

All positive p give new signatures, since x exceeds both r and s, and the baseline has at most c+e double pairs there. If S=L, then d ≥ L, so even p=0 is new. The inequality follows with j = U+V, or one greater in that tie, by the lemma `long_tail`.

### When d ≥ f

Append up to min(e,g) double pairs to the right of C^f D^e C^f. Hence we can use W = max(U,min(e,g)) extras by choosing the best one of the three constructions. By `short_tail`, 2M+2W ≥ a+c+e+g. Equality requires either a=g and c=e, or a=e and g=c.

Only equality with S=L needs another signature. Since d ≥ f, either d=f or b=f<d.

* If d=f, use D^p C^d D^e C^d D^q with 0 ≤ p ≤ c and 0 ≤ q ≤ min(e,g). The midpoint lies in D^e because |p−q| ≤ e. Each positive sum p+q contributes a distinct new signature. In both equality patterns c+min(e,g) > W, so this family alone supplies enough extras.
* If b=f<d and c<e then a=e, g=c and W=c. At x=b extend around D^c on the left, adding all counts c+1 through 2c. Extending around D^e on the right by g adds e+c > 2c.
* If b=f<d and c=e, choose the W=U extras at x=b. In addition take C^u D^c C^d D^c C^v with (u,v)=(0,0) for d even or (1,0) for d odd. This gives x=ceil(d/2) and t=2c, which beats every baseline count since d ≥ f. If x=b, instead take (u,v)=(1,1) for even d or (1,2) for odd d. In the odd case d=2b−1>b guarantees b≥2. The midpoint splits the central C run at a pair boundary and the new signature has x=b+1, avoiding all the extras at x=b.

Thus 2N ≥ n in the seven-run case.

## Implication for the original problem

At length n=2k+1 pairs, an integer count N ≥ n/2 forces at least k+1 actual types. The exception from the shorter-run proof has form D^a C^(2h+1) D^a. Exactly this family is handled for the full word by the [conditional reduction](reductions/oeis-a268084.R1.H2.R1.H2.R1.lean) through the ordinary, pure and bookend cases. Hence a counterexample with only one double color in an alignment would have to have at least four stretches of ordinary pairs in that alignment.

The [small-case checker](search/stretches.py) verifies factor containment, the center condition, and the size of the union of the constructed signatures. [Recorded output](search/stretches.log) covers all 163,296 choices with seven positive run lengths from 1 to 6 and c ≤ e, including all four tie cases. These finite checks supplement the proof.
