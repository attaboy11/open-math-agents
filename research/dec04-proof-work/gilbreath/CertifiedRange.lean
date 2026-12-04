import ConeTable
import FiniteRange
import CertAll

theorem GilbreathRange.row97_bound : OMA.R_oeis_a358692_R1_H3_R1.H1 :=
  GilbreathRows.checked GilbreathPrimes.pAt_eq_nth

theorem GilbreathRange.prefix8192 (n : ℕ) (hn : 3 ≤ n) (hb : n ≤ 8192) :
    OMA.S_oeis_a358692.g n 0 = 1 :=
  GilbreathRange.finite_range GilbreathPrimes.pAt_eq_nth GilbreathRange.row97_bound n hn hb

#print axioms GilbreathRange.row97_bound
#print axioms GilbreathRange.prefix8192
