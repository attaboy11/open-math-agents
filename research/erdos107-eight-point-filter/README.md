# Erdős 107: an eight-point realizability test and a two-point replacement theorem

The $500 Erdős–Szekeres problem asks for the exact bound for every polygon size. Its first open case asks whether every set of 33 points in general position contains seven in convex position. This run proved new restricted results on that case. The unrestricted case and the prize remain open. [Problem and prize](https://www.erdosproblems.com/107)

## A counterexample cannot be obtained by moving any two points of this drawing

The December 3 drawing has exactly one convex heptagon. **Whichever two of the 33 points are removed, any two general-position replacements anywhere in the plane still leave a convex heptagon.** The 31 retained points may also move, provided all their triangle orientations are preserved. The certificates cover all 528 unordered pairs. In 325 cases the original seven vertices survive. The other 203 cases are covered by checked geometric premises and independently replayed Boolean refutations. For one specified choice, even five points may be replaced arbitrarily, provided the other 28 retain their orientation pattern. [All-pairs coverage](ext-review/two-point-coverage.json) · [28-point theorem and certificates](two/replay/RESULTS.md) · [The drawing](https://github.com/attaboy11/open-math-agents/blob/4736169fa5e71db03e2d6a39991cbd2eadccf04a/research/erdos107-variable-gaps/search/one-heptagon.png)

An independent sweep of all single-point placements for the seven vertices of the unique heptagon covered 765,352 cells of the plane. Exactly 2,982 cells still give precisely one heptagon. Altering another label preserves the original seven. [Sweep and complete distributions](extension/README.md)

## A fresh search outside the verified cases

We also tested 92,000 proposed changes moving 6–13 distinct points together, always including at least one vertex of the old heptagon. The search found 89,069 different general-position sign patterns. Of those, 76,866 destroyed the old heptagon and differed from every tested compact-core restriction in the original labeling and its global reflection. The best drawing in this group had exactly eight convex heptagons. An independent integer count confirmed that it had no convex eight-point subset. No counterexample was found. [Search and exact scope](joint-search/README.md) · [Final count](joint-search/audit.json)

## Exactly which eight-label patterns can be straightened?

For eight points labeled in horizontal order, exactly 96 of the 1,232,944 possible four-point-consistent triangle-sign patterns have no straight realization in that order. We turned the published projective classification into 64 seven-sign checks that detect precisely these 96. The proof uses the established Ringel classification, Lean-checked coordinate theorems and an exhaustive finite census. The projective classification itself is a cited mathematical input. [Proof, checker and counts](eight/README.md) · [Independent review](eight/review.md) · [Prior classification](https://doi.org/10.1007/s00454-012-9470-0)

The checker finds two impossible eight-label restrictions in a 32-label candidate that passed the four former rules on every group of nine labels. It supplies a blocking clause for each. On 33 actual points it checked all 13,884,156 eight-point restrictions without excluding the drawing. A separate family of 4,462 new nine-label clauses, each with its own checked refutation, covers all 7,456 further ordered forms of Ringel beyond the earlier eight. [32-label witness](composition/README.md) · [Orbit proofs](orbits/README.md) · [Scan a solver model](eight/separate.py)

This gives a way to detect and discard impossible candidates during the unrestricted search. All six unconditioned bounded runs remained undecided. These new results are recorded as research contributions. We checked all 51 registered #107 steps. The closest one asks for every eligible 33-label configuration, and its hypotheses supply no particular 28- or 31-point orientation pattern. One root assignment, zero new upstream submissions, zero new credited solves. [Closest target](https://lefttosolve.com/api/problems/Erdos107.erdos_107.R1.H1.R1.H3.R1.H1) · [Upstream verdicts](upstream-status.json) [Matched trials](eight/paired.json) · [Directed time](run.json)

## Replay

Run `python3 eight/census.py`, `python3 composition/model.py`, and `python3 ext-review/combine_public.py` from this directory for three short checks. For the geometric multi-point certificates use the [compact replay package](two/replay/README.md) and the [two-point certificates](ext-review/broad/README.md). The original CaDiCaL encoder and signed-area source are included where needed. The mathematical credit for the nine-line obstruction belongs to Gerhard Ringel. Jeremy Carroll published the table used here. [Ringel and Carroll sources](orbits/README.md) · [Scope of the classification](literature/Ringel-and-ordered-realizability.md)
