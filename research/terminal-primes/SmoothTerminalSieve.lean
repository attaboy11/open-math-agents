import Std

namespace SmoothTerminalSieve

/-- Divisors of both 2^48 - 1 and 11^48 - 1 used by the sieve. -/
def moduli : List Nat := [3, 5, 7, 13, 17, 97, 241]

/-- Whether a residue pair survives the listed divisibility tests. -/
def survives (i j : Nat) : Bool :=
  moduli.all (fun d => (2^i * 11^j) % d != 1)

private theorem modulus_facts {d : Nat} (hd : d ∈ moduli) :
    1 < d ∧ d ≤ 241 ∧ 2^48 % d = 1 ∧ 11^48 % d = 1 := by
  simp [moduli] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem reduce_pow (b a d : Nat) (unit : b^48 % d = 1) :
    b^a % d = b^(a%48) % d := by
  conv => lhs; rw [← Nat.div_add_mod a 48, Nat.pow_add, Nat.pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (b^48), unit]
  simp

/-- Every prime above the largest modulus in the pure-terminal family
    gives an admissible residue pair. -/
theorem necessary {q i j : Nat} (large : 241 < q)
    (prime : ∀ d, d ∣ q → d = 1 ∨ d = q) (shape : q+1 = 2^i * 11^j) :
    survives (i%48) (j%48) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨lo, hi, two, eleven⟩ := modulus_facts hd
  simp only [bne_iff_ne]
  intro bad
  have h : (q+1) % d = 1 := by
    rw [shape, Nat.mul_mod, reduce_pow 2 i d two, reduce_pow 11 j d eleven, ← Nat.mul_mod]
    exact bad
  have div : d ∣ q := by
    refine ⟨(q+1)/d, ?_⟩
    have := Nat.mod_add_div (q+1) d
    omega
  rcases prime d div with eq | eq <;> omega

/-- The exact number of surviving exponent pairs in a 48 by 48 block. -/
theorem survivor_count :
    ((List.range 48).map (fun i =>
      ((List.range 48).filter (fun j => survives i j)).length)).sum = 512 := by
  decide +kernel

/-- In the common i=1 case, only these thirteen j residues survive. -/
theorem linear_row :
    ((List.range 48).filter (fun j => survives 1 j)) =
      [0,6,8,12,18,20,24,26,32,36,38,42,44] := by
  decide +kernel

/-- A common exponent divisor would make q+1 a proper power with base
    at least eleven, so base minus one is a nontrivial proper divisor of q. -/
theorem coprime_exponents {q i j : Nat} (hj : 0 < j)
    (prime : ∀ d, d ∣ q → d = 1 ∨ d = q) (shape : q+1 = 2^i * 11^j) :
    i.Coprime j := by
  let g := Nat.gcd i j
  have pos : 0 < g := Nat.gcd_pos_of_pos_right _ hj
  suffices g ≤ 1 by change g = 1; omega
  apply Classical.byContradiction
  intro small
  have big : 1 < g := by omega
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left i j
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right i j
  change i = g*u at hu
  change j = g*v at hv
  have vn : v ≠ 0 := by intro eq; simp [eq] at hv; omega
  let b := 2^u*11^v
  have lb : 11 ≤ b := by
    have one : 1 ≤ 2^u := Nat.pow_pos (by decide)
    have eleven : 11^1 ≤ 11^v := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [b] using Nat.mul_le_mul one eleven
  have power : q+1 = b^g := by
    rw [shape,hu,hv,Nat.mul_comm g u,Nat.mul_comm g v,Nat.pow_mul,Nat.pow_mul,Nat.mul_pow]
  have residue : b%(b-1) = 1 := by
    have h : 1 < b-1 := by omega
    conv => lhs; lhs; rw [show b = 1+(b-1) by omega]
    simpa using Nat.mod_eq_of_lt h
  have div : b-1 ∣ q := by
    have h : (q+1)%(b-1) = 1 := by
      rw [power,Nat.pow_mod,residue]; simpa using Nat.mod_eq_of_lt (by omega : 1 < b-1)
    refine ⟨(q+1)/(b-1), ?_⟩
    have := Nat.mod_add_div (q+1) (b-1)
    omega
  have smaller : b^1 < b^g := Nat.pow_lt_pow_of_lt (by omega) big
  rw [Nat.pow_one, ← power] at smaller
  rcases prime _ div with eq | eq <;> omega

end SmoothTerminalSieve
