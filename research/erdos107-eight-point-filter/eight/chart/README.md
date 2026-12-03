# From homogeneous coordinates to an ordered affine realization

`OrderedChart.lean` proves that if eight homogeneous vectors `v₀,…,v₇` and a ninth vector `u` satisfy `[vᵢ,vⱼ,u]>0` for every `i<j`, there are eight real affine points in strictly increasing horizontal order with the same signs on every ordered triple. Here `[v,w,z]` is the determinant of the matrix with those vectors as rows. The main theorem is `OrderedChart.homogeneous_to_affine`.

In endpoint coordinates take `v₀=(1,0,0)`, `v₇=(0,1,0)`, `u=(0,0,1)`, and write `vᵢ=(aᵢ,bᵢ,cᵢ)`. The two endpoint minors are `[v₀,vᵢ,u]=bᵢ` and `[vᵢ,v₇,u]=aᵢ`. For each interior label both are positive. Each endpoint has weight one. Set `sᵢ=aᵢ+bᵢ` and use the affine points `Pᵢ=(bᵢ/sᵢ,cᵢ/sᵢ)`. The source checks the identities

```text
(x_j − x_i) s_i s_j = [v_i,v_j,u]
area(P_i,P_j,P_k) s_i s_j s_k = [v_i,v_j,v_k].
```

The strict positivity of every weight gives the horizontal-order equivalence and preserves the triple signs. For vectors in an arbitrary original basis, the proof uses the cofactor vector `C(v)=([v,v₇,u],[v₀,v,u],[v₀,v₇,v])`. Writing `D=[v₀,v₇,u]>0`, the transformed pair brackets acquire a factor `D` and the triple brackets acquire a factor `D²`. The coordinate calculation therefore applies directly to the original input.

The finite classification of sign patterns is a separate calculation. The lemma here supplies its homogeneous-to-affine implication.

## Replay

From a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
lake env lean -j 2 /path/to/OrderedChart.lean
```

The source ends with five axiom audits. Their output, the toolchain and the source checksum are recorded in `receipt.json`.
