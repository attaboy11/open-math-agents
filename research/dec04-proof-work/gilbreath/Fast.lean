import Core

/-! A bounded, directly executable small-prime trial predicate. -/

namespace GilbreathPrimes

def factorial425 : ℕ := 15977543825580449039059028491802903127380338791863483049128370991067108396625766050267688895710574429084998108101039700641517381873763319601028149484002114693798393699491396328947757831366620306555297082031175675213705798463163227066295062015432599288847760596340315258786855260497719902961743066792834934241285332466334330976532707258804959387324668690208796476945391790915591031353635928193404280314886136458335477631166936908618143948819872191817526972357414781307615320059024031912964120178430314558792157725588006914593404752298568543044309034599056012503965564056636054142381603688108699830585169089536136973697948594333529771072449681268640636424890253957698622305602915377337745834781001890868690302403007357837222872688402785347907470873020865015995233051392945984572795828503249504365669280534212772911921618337423949824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem factorial425_ok : factorial425 = Nat.factorial 425 := by decide +kernel

def gcdPrime (n : ℕ) : Bool :=
  if n < 426 then decide n.Prime else n.gcd factorial425 == 1

theorem gcdPrime_spec {n : ℕ} (hn : n ≤ 180504) : gcdPrime n = true ↔ n.Prime := by
  by_cases low : n < 426
  · simp [gcdPrime, low]
  simp only [gcdPrime, if_neg low, beq_iff_eq, factorial425_ok]
  constructor
  · intro hg
    by_contra nonprime
    have hsq := Nat.minFac_sq_le_self (show 0<n by omega) nonprime
    have hlt : n.minFac ≤ 425 := by nlinarith
    have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
    have hbad := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hpr.pos hlt)
    rw [hg, Nat.dvd_one] at hbad
    exact hpr.ne_one hbad
  · intro hp
    have := hp.coprime_iff_not_dvd.mpr (show ¬n ∣ Nat.factorial 425 by rw [hp.dvd_factorial]; omega)
    exact this

def gcdScan (start span : ℕ) : List ℕ := (List.range' start span).filter gcdPrime

theorem scan_eq_gcdScan {start span : ℕ} (h : start + span ≤ 180504) :
    scan start span = gcdScan start span := by
  induction span generalizing start with
  | zero => simp [scan, gcdScan]
  | succ n ih =>
    have step := @ih (start+1) (by omega)
    rw [scan, step]
    simp only [gcdScan, List.range'_succ, Nat.add_one, List.filter_cons]
    by_cases hp : start.Prime <;> simp_all [gcdPrime_spec (show start ≤ 180504 by omega)]

end GilbreathPrimes
