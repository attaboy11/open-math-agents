# Resuming the remaining scalar identity

The full compiled Lean computation returns 110,661,531,594 on the 25,988 actual shape classes. The theorem in Rank32Distinct.lean reduces the true sum over positive coarse compositions to this exact list expression. The remaining arithmetic checks are independent and resumable.

Compile ScalarChunks.lean after Rank32Count.lean. It proves that successive slices telescope and that the suffix after entry 25,988 is empty. Keep the pinned project Mathlib and the compiled modules on LEAN_PATH. The script adds the directory containing its local source and the checkpoint directory. Use persistent scratch space for a long run.

```sh
python3 resume_scalar.py --lean /path/to/lean --work /path/to/scalar-checkpoint --generate-only
python3 resume_scalar.py --lean /path/to/lean --work /path/to/scalar-checkpoint --max-batches 1
python3 resume_scalar.py --lean /path/to/lean --work /path/to/scalar-checkpoint
```

The default batch size is 64, giving 407 batches. Python independently generates candidate values from an actual representative of each class using exact fractions, checks the whole sum and an independent eight-shape checkpoint, and emits ordinary Lean files. Each batch proves its native rational equality with `decide +kernel`. A lock allows one runner per checkpoint. The manifest records the pinned compiler, input-source hashes, batch size and expected values. Every completed object has a SHA-256 receipt, and the runner reuses it only with matching source and bytes. A failed batch keeps its compiler log. The final file imports all batch proofs, proves each rational addition in the kernel, and invokes the checked telescoping theorem to derive the full list-demand identity.

The success condition is a clean Total32.log, the three allowed axioms reported for R32Scalar.actual, and Total32 in checked.json. The separate electrical positivity statement for the 181,440,675 incidences remains open after a successful scalar check. The scripts assume matching precompiled symbolic modules, as with the accompanying Lean proofs.
