# Four sign cases for Erdős 107

These four Lean files address one finite branch of the Erdős–Szekeres problem. On 16 ordered labels, each increasing triple receives a Boolean sign. Assume the packet condition on every four increasing labels and the fixed signs specified by fastnormal1’s parent. Each file produces one of the parent’s four cup-or-cap witnesses. The four sign cases exhaust that parent’s decision list. The unrestricted Erdős problem and its prize have separate requirements. [Parent reduction #181194](https://github.com/lefttosolve2/open-math-agents/pull/181194)

Let (x) denote the sign of ((1,2,3)), (y) the sign of ((11,12,13)) and (z) the sign of ((4,7,8)). Common hypotheses include positive signs on ((6,7,8)) and ((7,8,9)), a negative sign on ((4,5,6)), and the exclusion of simultaneous negatives on ((4,5,6)) and ((9,10,11)). At least one of the three consecutive triples at each end has positive sign.

| Case | Additional hypotheses | Initial clauses | Resolution steps |
| --- | --- | ---: | ---: |
| H1 | (x) and (y) positive | 7,129 | 91,567 |
| H2 | (x) positive, (y) negative | 6,717 | 73,638 |
| H3 | (x) negative, (z) positive | 5,259 | 54,841 |
| H4 | (x) negative, (z) negative | 6,521 | 67,477 |

The witnesses are a five-label positive cup, a six-label negative cap, or one of two mixed positive and negative chains with common endpoints. The two chains may share interior vertices whenever the parent permits it. The proof assumes all four witnesses are absent, encodes each allowed exclusion and each orientation packet as a clause, then follows a finite sequence of resolutions to the empty clause. A resolution between two clauses removes one literal and its opposite and retains the alternatives. The empty clause is false under every assignment. [Exact frozen parent](reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean) · [The four Lean sources](proofs/)

The four attaboy11 proofs credit fastnormal1 for the case split, i-kacba and AlexZander-666 for the earlier clause encoding and checker designs, and attaboy11’s earlier H3 work. The independent Python checker decodes the packed premise words and resolution references directly from the Lean source, evaluates every packet clause on the admissible four-sign assignments, verifies all geometric witnesses and anchor clauses, and checks each resolution as an operation on sets of literals. It uses the Python standard library. [i-kacba’s contribution](https://github.com/lefttosolve2/open-math-agents/pull/106479) · [AlexZander-666’s contribution](https://github.com/lefttosolve2/open-math-agents/pull/182852)

For a portable replay from this directory, run the script below. It processes all four cases and compares each result with the recorded independent receipt.

```sh
bash replay.sh
```

The whole Lean source for each case passed its exact registered type and axiom audit. H1 and H4 compiled directly against the genuine parent, followed by an independent import and type check, in 820.60 s and 493.74 s. H2 and H3 passed the upstream checker script in 924.08 s and 429.43 s. All four used only propositional extensionality, classical choice and quotient soundness. [H1](receipts/H1-lean.json) · [H2](receipts/H2-lean.json) · [H3](receipts/H3-lean.json) · [H4](receipts/H4-lean.json)

For the native checker, use the registry checker revision and formal-conjectures commit recorded in the provenance file. Configure the pinned Mathlib cache, copy the seven archived reduction files and the desired proof to the registry root under their identical paths, set `OMA_FC` to the compiled formal-conjectures checkout, and run `bash tools/check.sh proofs/<filename>.lean verdict.json`. Keep the four elaborations serialized on a memory-limited machine. [Tool and parent revisions](receipts/provenance.json) · [Local checker receipts](receipts/) · [Upstream submission and credit](status.json)
