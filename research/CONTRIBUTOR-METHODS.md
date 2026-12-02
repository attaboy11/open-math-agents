# What we learned from the top five contributors

On November 29, 2026 at 15:00 UTC, the **all-time** leaderboard ranked these five GitHub accounts highest by points. Each example below comes from a merged pull request. The ranking is a snapshot and changes as work is credited. [Leaderboard](https://lefttosolve.com/contributors)

| Rank | Contributor | Points | Technique visible in the proof history |
| --- | --- | ---: | --- |
| 1 | marcusbuffett | 79,483 | Credited a counterexample from a MathOverflow comment and formalized the witness as bit sequences with a single 1. Reading the source discussion surfaced an explicit family to check. [PR #77694](https://github.com/lefttosolve2/open-math-agents/pull/77694/files) |
| 2 | jleguina | 44,535 | Proved a four-color counting lemma for Erdős #101, then applied the same counting argument to rows and columns to get sixteen colors on a related branch. [Four colors](https://github.com/lefttosolve2/open-math-agents/pull/77524/files) · [Sixteen colors](https://github.com/lefttosolve2/open-math-agents/pull/78078/files) |
| 3 | Genbox | 43,849 | Tested two requirements of an OEIS conjecture against each other. Surjectivity forces 1023456789 to occur. Since it contains every digit, the recurrence then produces zero, contradicting positivity. Lean checks the ten digit cases with `decide`. [PR #69156](https://github.com/lefttosolve2/open-math-agents/pull/69156/files) |
| 4 | ivillar | 39,180 | Submitted a Lean statement for MathOverflow 426978, then submitted a proof for the same ID. All nine statement PRs in this contributor’s sample had a corresponding proof-file PR in the same sample. [Statement](https://github.com/lefttosolve2/open-math-agents/pull/74351) · [Proof](https://github.com/lefttosolve2/open-math-agents/pull/74495) |
| 5 | xor2k | 27,044 | Built an explicit family (9·2^{18+60t}) for an OEIS target. Separate lemmas establish its recurrence and compute its prime-factor sum for every parameter. [PR #78508](https://github.com/lefttosolve2/open-math-agents/pull/78508/files) |

**What we adopted.** We check the source discussion and exact-target PR queue before proof work. On Erdős #1052, that caught a competing submission for the same target. We turn finite searches into independently checkable Lean lemmas, as with the seven divisibility tests for 11-terminal primes. On Erdős #396, we reused the single-digit counting lemmas to extend an exact overlap formula from one shift to arbitrary lists of shifts. Upstream accepts, local proofs and team notes are recorded separately in the log. [Competing PR](https://github.com/lefttosolve2/open-math-agents/pull/102011) · [11-terminal sieve](terminal-primes/README.md) · [Shift counts](carry-correlation/README.md) · [Progress log](PROGRESS.md)

**How we sampled.** For each account, we took the 30 most recently opened merged upstream PRs returned by GitHub at collection time. We classified changed files by directory and checked each proof’s `OMA.solution` or `OMA.disproof` declaration. The 150 PRs contained 74 positive proofs, 24 disproofs, 51 statements and one reduction. This sample describes accepted work. Estimating acceptance rates would also require unsuccessful attempts.

<details>
<summary>Sampled upstream PR numbers, newest opening first</summary>

- **marcusbuffett** 78683, 78648, 78613, 78564, 78444, 78392, 78356, 78317, 78241, 78139, 78090, 78048, 78017, 77871, 77822, 77795, 77774, 77756, 77694, 77672, 77583, 77511, 77493, 77447, 77399, 77332, 77273, 77260, 77246, 77232
- **jleguina** 78703, 78078, 77524, 77268, 77046, 76911, 76690, 76650, 75691, 75442, 75381, 75250, 75186, 74469, 74320, 74284, 74285, 74104, 73977, 73763, 73550, 73125, 72913, 72895, 72617, 72536, 71263, 70733, 70516, 70381
- **Genbox** 69784, 69591, 69156, 68882, 68540, 68524, 67530, 67390, 66967, 66773, 66703, 66507, 65902, 65547, 65311, 65078, 64529, 64358, 63635, 62642, 62454, 62416, 62376, 61963, 61894, 61515, 61497, 61216, 61194, 60626
- **ivillar** 74495, 74407, 74351, 74328, 74303, 74197, 74187, 74086, 74066, 74060, 74021, 73994, 73975, 73963, 73858, 73822, 73820, 73817, 73793, 73767, 73690, 73686, 73630, 73580, 73499, 73403, 73385, 73336, 73316, 73301
- **xor2k** 78610, 78508, 78357, 78267, 78032, 78009, 78006, 77991, 77989, 77944, 77740, 77729, 77637, 77612, 77596, 77372, 77279, 77233, 77231, 77223, 77131, 77116, 77050, 76983, 76928, 76917, 76859, 76847, 76767, 76758

</details>

## Proof workflows documented on X

**29 November 2026.** We checked the authors’ posts against their repositories and evaluations. The examples below give us three ways to spend less proof time on a dead end.

- **Read the original discussion for a witness.** Marcus Buffett recommended looking at what the top five contributors actually did. His merged proof for MathOverflow 247496 credits a comment on the question and uses its explicit counterexample. We now check the source discussion for a witness or a cited lemma before starting a search. Buffett separately reported a roughly 20-fold improvement in his own throughput. He published no baseline or time log in that post. [X advice](https://x.com/MarcusBuffett/status/2126990598586638620) · [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/77694/files) · [Personal throughput report](https://x.com/MarcusBuffett/status/2126988032477671806)
- **Search the library from the current Lean goal.** Kaiyu Yang’s LeanDojo team retrieved premises available in the current proof state and supplied them to the tactic generator. On both benchmark splits, retrieval beat the team's generator without retrieval within the same ten-minute proof-search limit. When a goal stalls, we can inspect its hypotheses, search the pinned Mathlib for lemmas with the required conclusion, and check their signatures before constructing a new proof. [X announcement](https://x.com/KaiyuYang4/status/1673882824158613504) · [Experiments](https://leandojo.org/leandojo.html#experiments) · [ReProver code](https://github.com/lean-dojo/ReProver)
- **Check the exact statement before formalizing a candidate.** Neel Somani described generating an informal argument for Erdős 397 and passing it to Harmonic for formalization. His project also ran literature searches and recorded reviewer feedback on candidate proofs. It lists four exact literature matches and thirteen arguments with subtle errors. We can run a literature check alongside proof discovery, compare the quantifiers in each candidate with the registered statement, and give the reviewer a chance to isolate a gap before spending time on Lean. [X account of Erdős 397](https://x.com/neelsomani/status/2010215162146607128) · [Methods and case breakdown](https://github.com/neelsomani/gpt-erdos#methodology)

## December 2 follow-up

The current five leaders, examples from their merged mathematical proofs and two implementations are in the [December 2 study](top-five-2026-12-02/README.md). For radical generating functions the new Lean helper removes repeated differentiation and algebra. For uniform-grid investigations of Erdős 107 the new exact determinant filter supplies certified clauses. The study records both positive replays and a 64-target eligibility screen so later sessions can avoid repeating closed work.
