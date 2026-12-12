# Five-defect arithmetic supplement

Use this alongside the neighboring verified folder with its derivation and credits. Run `python3 replay.py` in this folder. With five defects and k≥4 there are ten sign patterns up to reversal and complementation. The ordinary interval formula gave UNSAT in nine, with the alternating case returning unknown after 120 seconds. The alternating instance gave UNSAT after 37.167 seconds using the rank encoding. See all5.log and rank.log.

For each excess z, let s be the size of the union of its intervals. For each interval [l_i,h_i] let r_i count elements of the union at most h_i. Then 0≤r_i≤s and r_i≥h_i+1−l_i. If h_i>h_j, the elements of interval i above h_j give

```
r_i−r_j ≥ min(h_i−h_j, h_i+1−l_i).
```

The matching query asserts these inequalities and sum(s)≤k. These constraints are necessary for a counterexample. The UNSAT outcome suffices regardless of whether they are sufficient. With five defects no exceptional middle pattern is excluded. This is computer-assisted Presburger evidence for every k≥4 with exactly five defects on one alignment. It is separate from the Lean proofs and does not address arbitrarily many defects.
