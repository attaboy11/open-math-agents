import OMAStatements.S_oeis_a217157

/-!
A217157. Extra decimal precision from the factors of the exponent.
The conjecture is by Chai Wah Wu, the statement by @warshanks, and the
three parent progressions by @mushfique-dgist (#183097). The digit
extraction argument is adapted from @attaboy11's earlier reduction
(c9c0a20956183790a3d6058e3f883667a01ba839).
-/
namespace DigitsLift
open OMA.S_oeis_a217157

private lemma expand (x m t k : ℕ) :
    ∃ u : ℕ, (x+m*t)^(k+1) = x^(k+1) + m*((k+1)*x^k*t) + m^2*u := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨(k+1)*x^k*t*t + u*(x+m*t), ?_⟩
    rw [pow_succ (x+m*t) (k+1), hu]
    ring

private lemma powLift {x m t k d : ℕ} (hk : 1 ≤ k) (hd : d ∣ k) (hm : d ∣ m) :
    (x+m*t)^k ≡ x^k [MOD m*d] := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨u, hu⟩ := expand x m t k
    obtain ⟨b, hb⟩ := hd
    obtain ⟨c, hc⟩ := hm
    have e : (x+m*t)^(k+1) = x^(k+1) + m*d*(b*x^k*t+c*u) := by
      rw [hu, hb, hc]
      ring
    unfold Nat.ModEq
    rw [e, Nat.add_mul_mod_self_left]

private lemma same_digit {a b i : ℕ} (he : a ≡ b [MOD 10^(i+1)]) :
    a / 10^i % 10 = b / 10^i % 10 := by
  unfold Nat.ModEq at he
  rw [pow_succ] at he
  rw [← Nat.mod_mul_right_div_self a (10^i) 10,
      ← Nat.mod_mul_right_div_self b (10^i) 10, he]

private lemma fromRow {a j q t s k d i : ℕ} (hq : q % s = t)
    (row : 1 ≤ k ∧ k ≤ 15 ∧ d ∣ k ∧ d ∣ 409600*(50000*s) ∧
      10^(i+1) ≤ (5*(a+409600*(j+50000*t)))^k ∧
      10^(i+2) ∣ 5^k*((409600*(50000*s))*d) ∧
      (5*(a+409600*(j+50000*t)))^k / 10^i % 10 =
      (5*(a+409600*(j+50000*t)))^k / 10^(i+1) % 10) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧
      HasRepeatedDigit ((5*a + 2048000*(j+50000*q))^k) := by
  obtain ⟨hk,hmax,hd,hm,hi,divs,dt⟩ := row
  let x := a+409600*(j+50000*t)
  let m := 409600*(50000*s)
  have e : 5*a + 2048000*(j+50000*q) = 5*(x+m*(q/s)) := by
    have h : q = t + s*(q/s) := by rw [← hq, Nat.mod_add_div]
    calc
      _ = 5*a + 2048000*(j+50000*(t+s*(q/s))) := by exact congrArg (fun w => 5*a + 2048000*(j+50000*w)) h
      _ = _ := by dsimp [x,m]; ring
  rw [e]
  have c : (5*(x+m*(q/s)))^k ≡ (5*x)^k [MOD 10^(i+2)] := by
    rw [mul_pow,mul_pow]
    exact ((powLift (x:=x) (t:=q/s) hk hd hm).mul_left' _).of_dvd divs
  have c1 := c.of_dvd (show 10^(i+1) ∣ 10^(i+2) by exact pow_dvd_pow _ (by omega))
  have d0 := same_digit c1
  have d1 := same_digit (i := i+1) c
  have bound : i+1 < (Nat.digits 10 ((5*(x+m*(q/s)))^k)).length := by
    apply (Nat.lt_digits_length_iff (by decide) _).mpr
    exact hi.trans (Nat.pow_le_pow_left (show 5*x ≤ 5*(x+m*(q/s)) by omega) k)
  refine ⟨k,hk,hmax,i,bound,?_⟩
  rw [← List.getD_eq_getElem _ 0 (show i < _ by omega), ← List.getD_eq_getElem _ 0 bound,
    Nat.getD_digits _ _ (by decide), Nat.getD_digits _ _ (by decide)]
  exact d0.trans (dt.trans d1.symm)

-- Generated witnesses

theorem extra464895 (z : ℕ) (h : z % 50000 ∈ ([8036,28036,33036] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((464895+2048000*(z))^k) := by
  let q := z / 50000
  have eq : z = z%50000 + 50000*q := (Nat.mod_add_div _ _).symm
  rw [eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with hz|hz|hz
  · rw [hz]
    exact fromRow (a:=92979) (j:=8036) (k:=10) (d:=10) (i:=16) (Nat.mod_one q) (by decide)
  · rw [hz]
    exact fromRow (a:=92979) (j:=28036) (k:=14) (d:=2) (i:=17) (Nat.mod_one q) (by decide)
  · rw [hz]
    exact fromRow (a:=92979) (j:=33036) (k:=10) (d:=10) (i:=16) (Nat.mod_one q) (by decide)

private lemma case1488895_1473_84_100 (q : ℕ) (hm : q % 100 = 84) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(1473+50000*q))^k) := by
  have sub : (q % 1000) % 100 = 84 := (Nat.mod_mod_of_dvd q (by decide : 100 ∣ 1000)).trans hm
  have casesQ : q % 1000 = 84 ∨
      q % 1000 = 184 ∨
      q % 1000 = 284 ∨
      q % 1000 = 384 ∨
      q % 1000 = 484 ∨
      q % 1000 = 584 ∨
      q % 1000 = 684 ∨
      q % 1000 = 784 ∨
      q % 1000 = 884 ∨
      q % 1000 = 984 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=1473) (k:=7) (d:=1) (i:=15) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=1) (d:=1) (i:=9) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=3) (d:=1) (i:=11) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=8) (d:=8) (i:=16) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=9) (d:=1) (i:=17) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=7) (d:=1) (i:=15) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=1) (d:=1) (i:=9) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=3) (d:=1) (i:=11) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=8) (d:=8) (i:=16) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=9) (d:=1) (i:=17) h (by decide)

private lemma case1488895_1473_4_10 (q : ℕ) (hm : q % 10 = 4) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(1473+50000*q))^k) := by
  have sub : (q % 100) % 10 = 4 := (Nat.mod_mod_of_dvd q (by decide : 10 ∣ 100)).trans hm
  have casesQ : q % 100 = 4 ∨
      q % 100 = 14 ∨
      q % 100 = 24 ∨
      q % 100 = 34 ∨
      q % 100 = 44 ∨
      q % 100 = 54 ∨
      q % 100 = 64 ∨
      q % 100 = 74 ∨
      q % 100 = 84 ∨
      q % 100 = 94 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=1473) (k:=9) (d:=1) (i:=16) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=1) (d:=1) (i:=8) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=2) (d:=2) (i:=9) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=13) (d:=1) (i:=18) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=6) (d:=2) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=9) (d:=1) (i:=16) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=1) (d:=1) (i:=8) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=2) (d:=2) (i:=9) h (by decide)
  · exact case1488895_1473_84_100 q h
  · exact fromRow (a:=297779) (j:=1473) (k:=6) (d:=2) (i:=13) h (by decide)

private lemma case1488895_1473_9_10 (q : ℕ) (hm : q % 10 = 9) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(1473+50000*q))^k) := by
  have sub : (q % 100) % 10 = 9 := (Nat.mod_mod_of_dvd q (by decide : 10 ∣ 100)).trans hm
  have casesQ : q % 100 = 9 ∨
      q % 100 = 19 ∨
      q % 100 = 29 ∨
      q % 100 = 39 ∨
      q % 100 = 49 ∨
      q % 100 = 59 ∨
      q % 100 = 69 ∨
      q % 100 = 79 ∨
      q % 100 = 89 ∨
      q % 100 = 99 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=1473) (k:=14) (d:=2) (i:=19) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=6) (d:=2) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=9) (d:=1) (i:=16) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=1) (d:=1) (i:=8) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=2) (d:=2) (i:=9) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=15) (d:=5) (i:=18) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=6) (d:=2) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=9) (d:=1) (i:=16) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=1) (d:=1) (i:=8) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=2) (d:=2) (i:=9) h (by decide)

private lemma case1488895_1473_0_1 (q : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(1473+50000*q))^k) := by
  have casesQ : q % 10 = 0 ∨
      q % 10 = 1 ∨
      q % 10 = 2 ∨
      q % 10 = 3 ∨
      q % 10 = 4 ∨
      q % 10 = 5 ∨
      q % 10 = 6 ∨
      q % 10 = 7 ∨
      q % 10 = 8 ∨
      q % 10 = 9 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=1473) (k:=7) (d:=1) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=4) (d:=4) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=9) (d:=1) (i:=15) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=6) (d:=2) (i:=12) h (by decide)
  · exact case1488895_1473_4_10 q h
  · exact fromRow (a:=297779) (j:=1473) (k:=7) (d:=1) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=4) (d:=4) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=9) (d:=1) (i:=15) h (by decide)
  · exact fromRow (a:=297779) (j:=1473) (k:=6) (d:=2) (i:=12) h (by decide)
  · exact case1488895_1473_9_10 q h

private lemma case1488895_7473_2_10 (q : ℕ) (hm : q % 10 = 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(7473+50000*q))^k) := by
  have sub : (q % 100) % 10 = 2 := (Nat.mod_mod_of_dvd q (by decide : 10 ∣ 100)).trans hm
  have casesQ : q % 100 = 2 ∨
      q % 100 = 12 ∨
      q % 100 = 22 ∨
      q % 100 = 32 ∨
      q % 100 = 42 ∨
      q % 100 = 52 ∨
      q % 100 = 62 ∨
      q % 100 = 72 ∨
      q % 100 = 82 ∨
      q % 100 = 92 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=7473) (k:=14) (d:=2) (i:=19) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=5) (d:=5) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=12) (d:=4) (i:=19) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=10) (d:=10) (i:=18) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=3) (d:=1) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=15) (d:=5) (i:=18) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=5) (d:=5) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=12) (d:=4) (i:=19) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=10) (d:=10) (i:=18) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=3) (d:=1) (i:=10) h (by decide)

private lemma case1488895_7473_6_10 (q : ℕ) (hm : q % 10 = 6) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(7473+50000*q))^k) := by
  have sub : (q % 100) % 10 = 6 := (Nat.mod_mod_of_dvd q (by decide : 10 ∣ 100)).trans hm
  have casesQ : q % 100 = 6 ∨
      q % 100 = 16 ∨
      q % 100 = 26 ∨
      q % 100 = 36 ∨
      q % 100 = 46 ∨
      q % 100 = 56 ∨
      q % 100 = 66 ∨
      q % 100 = 76 ∨
      q % 100 = 86 ∨
      q % 100 = 96 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=7473) (k:=4) (d:=4) (i:=11) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=3) (d:=1) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=1) (d:=1) (i:=8) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=15) (d:=5) (i:=18) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=7) (d:=1) (i:=14) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=4) (d:=4) (i:=11) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=3) (d:=1) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=1) (d:=1) (i:=8) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=14) (d:=2) (i:=19) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=7) (d:=1) (i:=14) h (by decide)

private lemma case1488895_7473_0_1 (q : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(7473+50000*q))^k) := by
  have casesQ : q % 10 = 0 ∨
      q % 10 = 1 ∨
      q % 10 = 2 ∨
      q % 10 = 3 ∨
      q % 10 = 4 ∨
      q % 10 = 5 ∨
      q % 10 = 6 ∨
      q % 10 = 7 ∨
      q % 10 = 8 ∨
      q % 10 = 9 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=7473) (k:=6) (d:=2) (i:=12) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=14) (d:=2) (i:=18) h (by decide)
  · exact case1488895_7473_2_10 q h
  · exact fromRow (a:=297779) (j:=7473) (k:=4) (d:=4) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=3) (d:=1) (i:=9) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=6) (d:=2) (i:=12) h (by decide)
  · exact case1488895_7473_6_10 q h
  · exact fromRow (a:=297779) (j:=7473) (k:=14) (d:=2) (i:=18) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=4) (d:=4) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=7473) (k:=3) (d:=1) (i:=9) h (by decide)

private lemma case1488895_16723_2_10 (q : ℕ) (hm : q % 10 = 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(16723+50000*q))^k) := by
  have sub : (q % 100) % 10 = 2 := (Nat.mod_mod_of_dvd q (by decide : 10 ∣ 100)).trans hm
  have casesQ : q % 100 = 2 ∨
      q % 100 = 12 ∨
      q % 100 = 22 ∨
      q % 100 = 32 ∨
      q % 100 = 42 ∨
      q % 100 = 52 ∨
      q % 100 = 62 ∨
      q % 100 = 72 ∨
      q % 100 = 82 ∨
      q % 100 = 92 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=16723) (k:=6) (d:=2) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=5) (d:=5) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=3) (d:=1) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=9) (d:=1) (i:=16) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=7) (d:=1) (i:=14) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=6) (d:=2) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=5) (d:=5) (i:=13) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=3) (d:=1) (i:=10) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=9) (d:=1) (i:=16) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=7) (d:=1) (i:=14) h (by decide)

private lemma case1488895_16723_0_1 (q : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(16723+50000*q))^k) := by
  have casesQ : q % 10 = 0 ∨
      q % 10 = 1 ∨
      q % 10 = 2 ∨
      q % 10 = 3 ∨
      q % 10 = 4 ∨
      q % 10 = 5 ∨
      q % 10 = 6 ∨
      q % 10 = 7 ∨
      q % 10 = 8 ∨
      q % 10 = 9 := by omega
  rcases casesQ with h|h|h|h|h|h|h|h|h|h
  · exact fromRow (a:=297779) (j:=16723) (k:=9) (d:=1) (i:=15) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=13) (d:=1) (i:=17) h (by decide)
  · exact case1488895_16723_2_10 q h
  · exact fromRow (a:=297779) (j:=16723) (k:=3) (d:=1) (i:=9) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=5) (d:=5) (i:=12) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=9) (d:=1) (i:=15) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=11) (d:=1) (i:=17) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=13) (d:=1) (i:=17) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=3) (d:=1) (i:=9) h (by decide)
  · exact fromRow (a:=297779) (j:=16723) (k:=5) (d:=5) (i:=12) h (by decide)

theorem extra1488895 (z : ℕ) (h : z % 50000 ∈ ([1473,7473,11723,16723,19973,36723,37473,38973,49973] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*(z))^k) := by
  let q := z / 50000
  have eq : z = z%50000 + 50000*q := (Nat.mod_add_div _ _).symm
  rw [eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with hz|hz|hz|hz|hz|hz|hz|hz|hz
  · rw [hz]
    exact case1488895_1473_0_1 q
  · rw [hz]
    exact case1488895_7473_0_1 q
  · rw [hz]
    exact fromRow (a:=297779) (j:=11723) (k:=12) (d:=4) (i:=17) (Nat.mod_one q) (by decide)
  · rw [hz]
    exact case1488895_16723_0_1 q
  · rw [hz]
    exact fromRow (a:=297779) (j:=19973) (k:=14) (d:=2) (i:=17) (Nat.mod_one q) (by decide)
  · rw [hz]
    exact fromRow (a:=297779) (j:=36723) (k:=12) (d:=4) (i:=17) (Nat.mod_one q) (by decide)
  · rw [hz]
    exact fromRow (a:=297779) (j:=37473) (k:=12) (d:=4) (i:=17) (Nat.mod_one q) (by decide)
  · rw [hz]
    exact fromRow (a:=297779) (j:=38973) (k:=12) (d:=4) (i:=17) (Nat.mod_one q) (by decide)
  · rw [hz]
    exact fromRow (a:=297779) (j:=49973) (k:=14) (d:=2) (i:=17) (Nat.mod_one q) (by decide)

end DigitsLift
