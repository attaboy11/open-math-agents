import OMAStatements.S_oeis_a217157

/- Positions are numbered from the units digit, starting with zero. -/
namespace Nines
open OMA.S_oeis_a217157

private lemma liftSquare (x m t : ℕ) :
    ∃ u, (x + (2*m)*t)^2 = x^2 + 4*m*u :=
  ⟨x*t + m*t^2, by ring⟩

private lemma period (a t : ℕ) :
    (5*(a+512*t))^16 ≡ (5*a)^16 [MOD 10^13] := by
  obtain ⟨u,h⟩ := liftSquare a 256 t
  obtain ⟨v,h'⟩ := liftSquare (a^2) 512 u
  obtain ⟨w,h''⟩ := liftSquare ((a^2)^2) 1024 v
  obtain ⟨r,h'''⟩ := liftSquare (((a^2)^2)^2) 2048 w
  have eq : (a+512*t)^16 = a^16 + 8192*r := by
    rw [show 16 = 2*2*2*2 by rfl, pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul]
    rw [h,h',h'',h''']
  rw [mul_pow,mul_pow,eq,mul_add]
  unfold Nat.ModEq
  rw [Nat.add_mod, ← mul_assoc, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
    (show 10^13 ∣ 5^16*8192 by decide) r),add_zero,Nat.mod_mod]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private lemma table : ∀ u : Fin 512, (5*u.val)^16 / 10^11 % 100 = 99 ↔
    5*u.val ∈ ([675,1025,1535,1885] : List ℕ) := by decide

theorem classification (n : ℕ) (hn : 5 ∣ n) :
    n^16 / 10^11 % 100 = 99 ↔ n%2560 ∈ ([675,1025,1535,1885] : List ℕ) := by
  obtain ⟨z,rfl⟩ := hn
  have hp := period (z%512) (z/512)
  rw [Nat.mod_add_div] at hp
  unfold Nat.ModEq at hp
  rw [show (10:ℕ)^13 = 10^11*100 by rfl] at hp
  rw [← Nat.mod_mul_right_div_self _ (10^11) 100,hp,
      Nat.mod_mul_right_div_self _ (10^11) 100,show 5*z%2560=5*(z%512) by omega]
  exact table ⟨z%512,by omega⟩

theorem sixteenth (n : ℕ) (hm : n % 2048000 ∈ ([1552895,464895,1488895] : List ℕ)) :
    HasRepeatedDigit (n ^ 16) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have e := (classification n (by omega)).mpr (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have h : 11+1 < (Nat.digits 10 (n^16)).length := by
    apply (Nat.lt_digits_length_iff (by decide) _).mpr
    exact le_trans (show 10^(11+1) ≤ (464895:ℕ)^16 by decide) (Nat.pow_le_pow_left (by omega) 16)
  refine ⟨11,h,?_⟩
  rw [← List.getD_eq_getElem _ 0 (show 11 < _ by omega), ← List.getD_eq_getElem _ 0 h,
    Nat.getD_digits _ _ (by decide), Nat.getD_digits _ _ (by decide)]
  omega
end Nines
