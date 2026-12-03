from pathlib import Path

pairs = [(c, d) for c in range(1,8) for d in range(1,54) if c*c*d < 54]
assert len(pairs) == 78
case_sources = []
for start in range(0,len(pairs),10):
    name = f'Cases{start//10}'
    case_sources.append(name)
    group = pairs[start:start+10]
    lines = ['import Semantics','namespace EgyptianCertificates.Record']
    for c,d in group:
        lines += ['set_option maxRecDepth 200000 in','set_option maxHeartbeats 0 in',
                  f'theorem case_{c}_{d} : ruledOut p {c} {d} = true := by decide +kernel']
    lines += ['end EgyptianCertificates.Record']
    Path(name + '.lean').write_text('\n'.join(lines)+'\n')
lines = ['import ' + name for name in case_sources] + ['namespace EgyptianCertificates.Record',
         'private def shapes : List (ℕ × ℕ) := [' + ','.join(f'({c},{d})' for c,d in pairs) + ']',
         'set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
         'private theorem exhaustive : ∀ c : Fin 8, ∀ d : Fin 54, (0<c.val ∧ 0<d.val ∧ c.val^2*d.val<54) → (c.val,d.val) ∈ shapes := by decide +kernel',
         'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
         'private theorem covered : ∀ q ∈ shapes, ruledOut p q.1 q.2 = true := by',
         '  unfold shapes',
         '  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]',
         '  exact ⟨' + ', '.join(f'case_{c}_{d}' for c,d in pairs) + '⟩',
         'theorem lower_bound {m : ℕ} (hm : m<54) : ¬ AtCost p m := by',
         "  rintro ⟨c,d,hc,hd,hm',hw⟩",
         '  have hcl : c < 8 := by',
         '    by_contra! h',
         '    have hp := Nat.pow_le_pow_left h 2',
         '    nlinarith [Nat.mul_le_mul_left (c^2) hd]',
         '  have hdl : d < 54 := by',
         '    have hp := Nat.pow_le_pow_left hc 2',
         '    nlinarith [Nat.mul_le_mul_right d hp]',
         "  exact ruledOut_sound hc hd (covered (c,d) (exhaustive ⟨c,hcl⟩ ⟨d,hdl⟩ ⟨hc,hd,hm'.trans_lt hm⟩)) hw",
         'theorem no_smaller : ¬ ∃ m < 54, AtCost p m := by',
         '  rintro ⟨m,hm,h⟩',
         '  exact lower_bound hm h',
         'end EgyptianCertificates.Record',
         '#print axioms EgyptianCertificates.Record.attained',
         '#print axioms EgyptianCertificates.Record.no_smaller']
Path('Record.lean').write_text('\n'.join(lines)+'\n')
