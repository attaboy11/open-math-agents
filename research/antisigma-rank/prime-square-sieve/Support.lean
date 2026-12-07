import Bounds

namespace AntisigmaSearch.Pruning
open OMA.S_oeis_a231364 Finset ArithmeticFunction

private theorem small_collision : ∀ a : Fin 100, ∀ d : Fin 5, 0 < a.val →
    2 ≤ d.val → antisigma (a.val+d.val) ≠ antisigma a.val := by decide +kernel

private theorem lower_at_gap {n d : ℕ} (hn : 1 < n) (hd : 2 ≤ d) (hd' : d ≤ 4)
    (hit : antisigma (n+d) = antisigma n) :
    (d+1)*(n+d) ≤ sigma 1 (n+d) + d*(d+1)/2 - 1 := by
  have left := AntisigmaCensus.ant_sigma (n := n) (by omega)
  have right := AntisigmaCensus.ant_sigma (n := n+d) (by omega)
  rw [hit] at right
  have lower := sigma_ge_self_add_one hn
  interval_cases d <;>
    first
    | have poly : (n+2+1)*(n+2) = (n+1)*n+4*n+6 := by ring
      omega
    | have poly : (n+3+1)*(n+3) = (n+1)*n+6*n+12 := by ring
      omega
    | have poly : (n+4+1)*(n+4) = (n+1)*n+8*n+20 := by ring
      omega

/-- Necessary prime divisibility of the larger endpoint at each possible non-adjacent gap. -/
theorem upper_support {n k : ℕ} (hn : 0 < n) (bound : n ≤ 29886160)
    (same : antisigma k = antisigma n) :
    (n+2 ≤ k → 2 ∣ k) ∧ (n+3 ≤ k → 6 ∣ k) ∧ (n+4 ≤ k → 30 ∣ k) := by
  have close := all_mates_within_four hn bound same
  by_cases far : n+2 ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ k)
    have dh : 2 ≤ d := by omega
    have dh' : d ≤ 4 := by omega
    by_cases small : n < 100
    · exact False.elim (small_collision ⟨n,small⟩ ⟨d,by omega⟩ hn dh same)
    have positive : 0 < n+d := by omega
    have budget : n+d ≤ 59772320 := by omega
    have lower := lower_at_gap (by omega : 1 < n) dh dh' same
    have two : 2 ∣ n+d := by
      by_contra bad
      have upper := sigma_without_two positive budget bad
      interval_cases d <;> omega
    have three (dn : n+3 ≤ n+d) : 3 ∣ n+d := by
      by_contra bad
      have upper := sigma_without_three positive budget bad
      interval_cases d <;> omega
    have five (dn : n+4 ≤ n+d) : 5 ∣ n+d := by
      by_contra bad
      have upper := sigma_without_five positive budget bad
      interval_cases d <;> omega
    have six (dn : n+3 ≤ n+d) : 6 ∣ n+d :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) two (three dn)
    exact ⟨fun _ => two, six, fun dn => Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 6 5) (six (by omega)) (five dn)⟩
  · exact ⟨by omega,by omega,by omega⟩

end AntisigmaSearch.Pruning
#print axioms AntisigmaSearch.Pruning.upper_support
