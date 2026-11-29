# Local verifier results, 29 November 2026

The project’s submission checker accepted the following files locally against their actual parent modules with Lean 4.33.1. Each receipt identifies the theorem, source digest, dependency revisions, and axioms used. Registry credit and upstream PR status are tracked in the [progress ledger](../PROGRESS.md).

| Checked file | Result |
| --- | --- |
| Erdős #1052 terminal-prime reduction | The original fork revision failed to elaborate the existential supplier predicate in the second child. Adding `open scoped Classical in` before `def H2` supplied decidability for that filter. Both extracted child statements are identical between runs. The repaired main theorem passes with the three standard project axioms and leaves the two child bounds open. [Receipt](erdos1052-reduction.json) · [Repaired source](https://github.com/attaboy11/open-math-agents/commit/be0f49f016e06d2d94d2b06ee301c211f3a815e0) |
| Erdős #396 low-prime carry failures | The checker accepted H2 of reduction #81395. For each fixed admissible progression, the positions failing a carry test below the registered cutoff have density zero. H1, the positive-density supply for the high-prime range, is a separate step. [Receipt](erdos396-low-prime.json) · [Checked source](https://github.com/attaboy11/open-math-agents/commit/6fc5294b05d7e6e03d18bd52bb47969e7f784ebc) · [Parent](https://github.com/lefttosolve2/open-math-agents/pull/81395) |

The same run also checked a witness for the factorial-pair count at 720. Its receipt accompanies the candidate and finite enumeration. [Factorial-pair evidence](../factorial-pairs/README.md)

## Further whole-file results

| Candidate | UTC finish | Local verdict | Evidence |
| --- | --- | --- | --- |
| z23, original | 19:22:57 | rejected | [Receipt](z23.json) |
| forced-4845823 | 19:24:23 | accepted | [Receipt](forced-4845823.json) |
| a225538-reduction | 19:24:52 | accepted | [Receipt](a225538-reduction.json) |
| a225538-child | 19:25:53 | accepted | [Receipt](a225538-child.json) |
| erdos1-110356 | 19:52:19 | accepted | [Receipt](erdos1-110356.json) |
| z23, explicit prime cases | 20:02:35 | accepted | [Receipt](z23-corrected.json) · [Signed fork proof](https://github.com/attaboy11/open-math-agents/commit/632dae00710ec8db0ee50e7dc8ea2f23f61d4ea4) |

The original z=23 whole-file candidate hit Lean’s recursion-depth limit at six membership checks. The 241 finite subcertificates passed separately. Its earlier upstream submission belongs to ChristFollower873461. The forced-divisor submission for the other #1052 step belongs to mijuny.
