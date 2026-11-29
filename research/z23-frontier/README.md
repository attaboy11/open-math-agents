# Finite search for the repeated prime 23

In one branch of Erdős #1052, a proposed unitary perfect number has 23 as its only repeated odd prime. The parent reduction gives six possible sets of mandatory simple prime divisors. The independent search below reaches one of 13 larger terminal sets or closes the branch using the published arithmetic tests. Each of the 13 sets is reached exactly once across the six searches. This is the finite computation used for the first hypothesis of the parent reduction. The other hypothesis, concerning configurations that actually contain a terminal set, remains a separate mathematical question. [Merged parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/80607)

Every starting set contains 7, 13, 103, 367, 733, 823, 4231, 8191 and 8461, plus the two primes in the first column. Each prime in the final column extends that row's starting set to one terminal set.

| Additional mandatory primes | States visited | Maximum depth | Terminal extensions |
|---|---:|---:|---|
| 16381, 194671 | 6,209 | 61 | 1685503, 3113647, 4315903 |
| 16381, 524287 | 2,220 | 55 | 775513 |
| 16921, 131071 | 9,163 | 70 | 4826071, 4845823, 12058531 |
| 16921, 135367 | 1,388 | 62 | 4315903 |
| 16921, 194671 | 524 | 54 | 524287, 775513, 1048447 |
| 16921, 262111 | 222 | 48 | 524221, 524287 |

Run `python3 check_frontier.py` from this directory. The script uses Python's standard library and exact integer arithmetic. It starts each search at depth one with 3 and 5 present and 23 and 16927 excluded from the set of simple odd primes. It checks each row's state count, depth and terminal identities. This traversal counts 19,726 states. The parent reduction reports 19,765 for its traversal. [Reproduction script](check_frontier.py)

The candidate Lean proof uses the search developed by @aroth01, @cristian-frunze and @ChristFollower873461. All 241 isolated Lean computations in the independent candidate passed local checks. The first whole-file replay stopped at six starting-row membership lemmas. After each was split into eleven explicit cases, the complete proof passed the pinned local project checker with its actual parent on 29 November 2026. @ChristFollower873461 opened the earlier upstream PR for the same hypothesis. [Signed corrected proof](https://github.com/attaboy11/open-math-agents/commit/632dae00710ec8db0ee50e7dc8ea2f23f61d4ea4) · [Full checker receipt](../full-checks-1900/z23-corrected.json). [Signed independent candidate](https://github.com/attaboy11/open-math-agents/commit/179743fc9838feb0000034d9f23549e98129bdee) · [Upstream submission for the same hypothesis](https://github.com/lefttosolve2/open-math-agents/pull/103270) · [Earlier search for the repeated prime 17](https://github.com/lefttosolve2/open-math-agents/pull/51649)
