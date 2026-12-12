import OMAStatements.S_oeis_a217157

-- The two remaining sets of quotient residues for OEIS A217157.
-- Credit: @attaboy11. The three parent residue classes are from @mushfique-dgist.
-- Digital repetition uses internal decimal positions, including neither leading nor padded digits.
namespace PreviousDigits
open OMA.S_oeis_a217157
private lemma same_digit {a b i : ℕ} (he : a ≡ b [MOD 10^(i+1)]) :
    a / 10^i % 10 = b / 10^i % 10 := by
  unfold Nat.ModEq at he
  rw [pow_succ] at he
  rw [← Nat.mod_mul_right_div_self a (10^i) 10,
      ← Nat.mod_mul_right_div_self b (10^i) 10, he]


private lemma fromRow {a K j z : ℕ} {k i : ℕ} (order : j ≤ z)
    (hz : z ≡ j [MOD K]) (row : 1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(a+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*K) ∧ (5*(a+409600*j))^k / 10^i % 10 = (5*(a+409600*j))^k / 10^(i+1) % 10) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(a+409600*z))^k) := by
  obtain ⟨hk,hmax,hi,divs,dt⟩ := row
  have hmod : a+409600*z ≡ a+409600*j [MOD 409600*K] := (hz.mul_left' 409600).add_left a
  have c : (5*(a+409600*z))^k ≡ (5*(a+409600*j))^k [MOD 10^(i+2)] := by
    rw [mul_pow,mul_pow]
    exact ((hmod.pow k).mul_left' _).of_dvd divs
  have c1 := c.of_dvd (show 10^(i+1) ∣ 10^(i+2) by exact pow_dvd_pow _ (by omega))
  have d0 := same_digit c1
  have d1 := same_digit (i := i+1) c
  have bound : i+1 < (Nat.digits 10 ((5*(a+409600*z))^k)).length := by
    apply (Nat.lt_digits_length_iff (by decide) _).mpr
    exact hi.trans (Nat.pow_le_pow_left (show 5*(a+409600*j) ≤ 5*(a+409600*z) by omega) k)
  refine ⟨k,hk,hmax,i,bound,?_⟩
  rw [← List.getD_eq_getElem _ 0 (show i < _ by omega), ← List.getD_eq_getElem _ 0 bound,
    Nat.getD_digits _ _ (by decide), Nat.getD_digits _ _ (by decide)]
  exact d0.trans (dt.trans d1.symm)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_0 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,4),(1,3),(1,2),(3,4),(1,3),(7,9),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(0+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_25 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(25+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(6,9),(5,7),(1,2),(3,4),(8,11)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(25+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(25+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_50 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(50+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(7,9),(5,7),(1,2),(1,4),(3,5),(5,8),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(50+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(50+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_75 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(75+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(2,5),(1,3),(6,9),(1,4),(1,2),(3,4),(3,5),(5,8),(2,4),(1,2),(1,4),(8,10),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(75+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(75+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_100 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(100+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(5,8),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(100+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(100+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_125 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(125+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,4),(1,3),(1,2),(3,4),(1,3),(7,9),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(11,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(125+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(125+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_150 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(150+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(6,9),(5,7),(1,2),(3,4),(8,11)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(150+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(150+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_175 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(175+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(7,9),(5,7),(1,2),(1,4),(3,5),(5,8),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(175+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(175+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_200 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(200+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(2,5),(1,3),(6,9),(1,4),(1,2),(3,4),(3,5),(5,8),(2,4),(1,2),(1,4),(8,10),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(200+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(200+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_225 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(225+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(5,8),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(225+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(225+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_250 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(250+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,4),(1,3),(1,2),(3,4),(1,3),(7,9),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(250+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(250+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_275 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(275+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(6,9),(5,7),(1,2),(3,4),(8,11)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(275+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(275+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_300 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(300+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(7,9),(5,7),(1,2),(1,4),(3,5),(5,8),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(300+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(300+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_325 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(325+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(2,5),(1,3),(6,9),(1,4),(1,2),(3,4),(3,5),(5,8),(2,4),(1,2),(1,4),(8,10),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(325+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(325+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_350 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(350+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(5,8),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(350+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(350+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_375 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(375+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,4),(1,3),(1,2),(3,4),(1,3),(7,9),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(375+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(375+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_400 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(400+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(6,9),(5,7),(1,2),(3,4),(8,11)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(400+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(400+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_425 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(425+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(7,9),(5,7),(1,2),(1,4),(3,5),(5,8),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(425+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(425+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_450 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(450+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(2,5),(1,3),(6,9),(1,4),(1,2),(3,4),(3,5),(5,8),(2,4),(1,2),(1,4),(8,10),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(450+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(450+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b310579_500_0_475 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(475+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(5,8),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(475+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(310579+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(310579+409600*j))^k / 10^i % 10 = (5*(310579+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(475+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b310579_500_0 (z : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k)) ∨ z%500 ∈ ([] : List ℕ) := by
  let t := (z%500)/1
  have ht : t < 500 := by dsimp [t]; omega
  by_cases h0 : t < 25
  · exact b310579_500_0_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)
  by_cases h25 : t < 50
  · exact b310579_500_0_25 ⟨t-25,by omega⟩ z (by dsimp [t]; omega)
  by_cases h50 : t < 75
  · exact b310579_500_0_50 ⟨t-50,by omega⟩ z (by dsimp [t]; omega)
  by_cases h75 : t < 100
  · exact b310579_500_0_75 ⟨t-75,by omega⟩ z (by dsimp [t]; omega)
  by_cases h100 : t < 125
  · exact b310579_500_0_100 ⟨t-100,by omega⟩ z (by dsimp [t]; omega)
  by_cases h125 : t < 150
  · exact b310579_500_0_125 ⟨t-125,by omega⟩ z (by dsimp [t]; omega)
  by_cases h150 : t < 175
  · exact b310579_500_0_150 ⟨t-150,by omega⟩ z (by dsimp [t]; omega)
  by_cases h175 : t < 200
  · exact b310579_500_0_175 ⟨t-175,by omega⟩ z (by dsimp [t]; omega)
  by_cases h200 : t < 225
  · exact b310579_500_0_200 ⟨t-200,by omega⟩ z (by dsimp [t]; omega)
  by_cases h225 : t < 250
  · exact b310579_500_0_225 ⟨t-225,by omega⟩ z (by dsimp [t]; omega)
  by_cases h250 : t < 275
  · exact b310579_500_0_250 ⟨t-250,by omega⟩ z (by dsimp [t]; omega)
  by_cases h275 : t < 300
  · exact b310579_500_0_275 ⟨t-275,by omega⟩ z (by dsimp [t]; omega)
  by_cases h300 : t < 325
  · exact b310579_500_0_300 ⟨t-300,by omega⟩ z (by dsimp [t]; omega)
  by_cases h325 : t < 350
  · exact b310579_500_0_325 ⟨t-325,by omega⟩ z (by dsimp [t]; omega)
  by_cases h350 : t < 375
  · exact b310579_500_0_350 ⟨t-350,by omega⟩ z (by dsimp [t]; omega)
  by_cases h375 : t < 400
  · exact b310579_500_0_375 ⟨t-375,by omega⟩ z (by dsimp [t]; omega)
  by_cases h400 : t < 425
  · exact b310579_500_0_400 ⟨t-400,by omega⟩ z (by dsimp [t]; omega)
  by_cases h425 : t < 450
  · exact b310579_500_0_425 ⟨t-425,by omega⟩ z (by dsimp [t]; omega)
  by_cases h450 : t < 475
  · exact b310579_500_0_450 ⟨t-450,by omega⟩ z (by dsimp [t]; omega)
  exact b310579_500_0_475 ⟨t-475,by omega⟩ z (by dsimp [t]; omega)

private lemma result1552895 (z : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(310579+409600*z))^k) := by
  simpa using b310579_500_0 z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_0 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(10,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(0+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_25 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(25+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(0,0),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(25+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(25+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_50 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(50+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,5),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(2,5),(1,3),(15,14),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(50+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(50+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_75 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(75+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(75+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(75+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_100 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(100+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(100+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(100+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_125 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(125+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(10,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(125+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(125+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_150 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(150+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(15,14),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(150+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(150+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_175 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(175+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,5),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(2,5),(1,3),(0,0),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(175+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(175+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_200 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(200+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(200+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(200+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_225 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(225+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(225+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(225+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_250 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(250+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(10,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(250+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(250+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_275 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(275+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(0,0),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(275+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(275+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_300 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(300+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,5),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(2,5),(1,3),(13,14),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(300+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(300+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_325 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(325+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(325+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(325+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_350 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(350+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(350+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(350+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_375 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(375+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(10,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(375+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(375+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_400 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(400+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(13,14),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(400+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(400+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_425 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(425+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,5),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(2,5),(1,3),(0,0),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(425+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(425+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_450 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(450+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(450+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(450+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_500_0_475 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(475+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(475+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([36,186,286,436] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(475+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_500_0 (z : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%500 ∈ ([36,186,286,436] : List ℕ) := by
  let t := (z%500)/1
  have ht : t < 500 := by dsimp [t]; omega
  by_cases h0 : t < 25
  · exact b92979_500_0_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)
  by_cases h25 : t < 50
  · exact b92979_500_0_25 ⟨t-25,by omega⟩ z (by dsimp [t]; omega)
  by_cases h50 : t < 75
  · exact b92979_500_0_50 ⟨t-50,by omega⟩ z (by dsimp [t]; omega)
  by_cases h75 : t < 100
  · exact b92979_500_0_75 ⟨t-75,by omega⟩ z (by dsimp [t]; omega)
  by_cases h100 : t < 125
  · exact b92979_500_0_100 ⟨t-100,by omega⟩ z (by dsimp [t]; omega)
  by_cases h125 : t < 150
  · exact b92979_500_0_125 ⟨t-125,by omega⟩ z (by dsimp [t]; omega)
  by_cases h150 : t < 175
  · exact b92979_500_0_150 ⟨t-150,by omega⟩ z (by dsimp [t]; omega)
  by_cases h175 : t < 200
  · exact b92979_500_0_175 ⟨t-175,by omega⟩ z (by dsimp [t]; omega)
  by_cases h200 : t < 225
  · exact b92979_500_0_200 ⟨t-200,by omega⟩ z (by dsimp [t]; omega)
  by_cases h225 : t < 250
  · exact b92979_500_0_225 ⟨t-225,by omega⟩ z (by dsimp [t]; omega)
  by_cases h250 : t < 275
  · exact b92979_500_0_250 ⟨t-250,by omega⟩ z (by dsimp [t]; omega)
  by_cases h275 : t < 300
  · exact b92979_500_0_275 ⟨t-275,by omega⟩ z (by dsimp [t]; omega)
  by_cases h300 : t < 325
  · exact b92979_500_0_300 ⟨t-300,by omega⟩ z (by dsimp [t]; omega)
  by_cases h325 : t < 350
  · exact b92979_500_0_325 ⟨t-325,by omega⟩ z (by dsimp [t]; omega)
  by_cases h350 : t < 375
  · exact b92979_500_0_350 ⟨t-350,by omega⟩ z (by dsimp [t]; omega)
  by_cases h375 : t < 400
  · exact b92979_500_0_375 ⟨t-375,by omega⟩ z (by dsimp [t]; omega)
  by_cases h400 : t < 425
  · exact b92979_500_0_400 ⟨t-400,by omega⟩ z (by dsimp [t]; omega)
  by_cases h425 : t < 450
  · exact b92979_500_0_425 ⟨t-425,by omega⟩ z (by dsimp [t]; omega)
  by_cases h450 : t < 475
  · exact b92979_500_0_450 ⟨t-450,by omega⟩ z (by dsimp [t]; omega)
  exact b92979_500_0_475 ⟨t-475,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_5000_36_0 (u : Fin 10) (z : ℕ) (hz : z%5000 = 36+500*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([536,1536,3036,4036,4536] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(7,11),(0,0),(2,6),(0,0),(11,15),(7,11),(0,0),(2,6),(0,0),(0,0)]
  have verify : ∀ v : Fin 10,
    let j := 36+500*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*5000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([536,1536,3036,4036,4536] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 36+500*(0+u.val)) (K := 5000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 5000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_5000_36 (z : ℕ) (prev : z%500 = 36) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([536,1536,3036,4036,4536] : List ℕ) := by
  let t := (z%5000)/500
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%5000)%500 = z%500 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_5000_36_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_5000_186_0 (u : Fin 10) (z : ℕ) (hz : z%5000 = 186+500*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(4,8),(5,9),(5,9),(1,5),(3,7),(4,8),(5,9),(5,9),(1,5),(3,7)]
  have verify : ∀ v : Fin 10,
    let j := 186+500*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*5000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 186+500*(0+u.val)) (K := 5000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 5000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_5000_186 (z : ℕ) (prev : z%500 = 186) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let t := (z%5000)/500
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%5000)%500 = z%500 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_5000_186_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_5000_286_0 (u : Fin 10) (z : ℕ) (hz : z%5000 = 286+500*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(15,15),(13,15),(7,11),(11,15),(2,6),(13,15),(15,15),(7,11),(15,15),(2,6)]
  have verify : ∀ v : Fin 10,
    let j := 286+500*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*5000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 286+500*(0+u.val)) (K := 5000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 5000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_5000_286 (z : ℕ) (prev : z%500 = 286) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let t := (z%5000)/500
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%5000)%500 = z%500 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_5000_286_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_5000_436_0 (u : Fin 10) (z : ℕ) (hz : z%5000 = 436+500*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,5),(3,7),(4,8),(5,9),(5,9),(1,5),(3,7),(4,8),(5,9),(5,9)]
  have verify : ∀ v : Fin 10,
    let j := 436+500*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*5000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 436+500*(0+u.val)) (K := 5000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 5000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_5000_436 (z : ℕ) (prev : z%500 = 436) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let t := (z%5000)/500
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%5000)%500 = z%500 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_5000_436_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_50000_536_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 536+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([15536,20536,40536,45536] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(6,11),(2,7),(3,8),(0,0),(0,0),(6,11),(2,7),(3,8),(0,0),(0,0)]
  have verify : ∀ v : Fin 10,
    let j := 536+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([15536,20536,40536,45536] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 536+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_50000_536 (z : ℕ) (prev : z%5000 = 536) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([15536,20536,40536,45536] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_50000_536_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_50000_1536_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 1536+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(9,14),(11,16),(8,13),(1,6),(12,16),(9,14),(12,16),(8,13),(1,6),(12,16)]
  have verify : ∀ v : Fin 10,
    let j := 1536+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 1536+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_50000_1536 (z : ℕ) (prev : z%5000 = 1536) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_50000_1536_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_50000_3036_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 3036+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([8036,28036,33036] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(11,16),(0,0),(6,11),(2,7),(3,8),(0,0),(0,0),(6,11),(2,7),(3,8)]
  have verify : ∀ v : Fin 10,
    let j := 3036+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([8036,28036,33036] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 3036+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_50000_3036 (z : ℕ) (prev : z%5000 = 3036) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([8036,28036,33036] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_50000_3036_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_50000_4036_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 4036+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,6),(12,16),(9,14),(12,16),(8,13),(1,6),(12,16),(9,14),(12,16),(8,13)]
  have verify : ∀ v : Fin 10,
    let j := 4036+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 4036+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_50000_4036 (z : ℕ) (prev : z%5000 = 4036) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_50000_4036_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b92979_50000_4536_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 4536+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(3,8),(4,9),(8,13),(10,15),(7,12),(3,8),(4,9),(8,13),(10,15),(7,12)]
  have verify : ∀ v : Fin 10,
    let j := 4536+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(92979+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(92979+409600*j))^k / 10^i % 10 = (5*(92979+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 4536+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b92979_50000_4536 (z : ℕ) (prev : z%5000 = 4536) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%50000 ∈ ([] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b92979_50000_4536_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

private lemma result464895 (z : ℕ) (clean : z%50000 ∉ ([8036,15536,20536,28036,33036,40536,45536] : List ℕ)) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k) := by
  rcases b92979_500_0 z with done|rest
  · exact done
  have layer : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([536,1536,3036,4036,4536] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
    rcases rest with h|h|h|h
    · rcases b92979_5000_36 z h with hit|remain
      · exact Or.inl hit
      · right; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
    · rcases b92979_5000_186 z h with hit|remain
      · exact Or.inl hit
      · right; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
    · rcases b92979_5000_286 z h with hit|remain
      · exact Or.inl hit
      · right; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
    · rcases b92979_5000_436 z h with hit|remain
      · exact Or.inl hit
      · right; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  rcases layer with hit|rem
  · exact hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rem
  rcases rem with h|h|h|h|h
  · rcases b92979_50000_536 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b92979_50000_1536 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b92979_50000_3036 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b92979_50000_4036 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b92979_50000_4536 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_0 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(0+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_25 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(25+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(25+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(25+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_50 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(50+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(9,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(50+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(50+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_75 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(75+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(11,13),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(75+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(75+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_100 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(100+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(9,12),(2,4),(1,3),(1,2),(2,5),(1,3),(0,0),(1,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(100+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(100+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_125 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(125+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(125+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(125+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_150 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(150+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(150+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(150+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_175 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(175+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(9,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(175+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(175+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_200 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(200+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(0,0),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(200+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(200+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_225 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(225+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(9,12),(2,4),(1,3),(1,2),(2,5),(1,3),(11,13),(1,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(225+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(225+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_250 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(250+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(250+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(250+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_275 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(275+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(275+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(275+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_300 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(300+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(9,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(300+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(300+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_325 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(325+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(11,13),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(325+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(325+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_350 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(350+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(9,12),(2,4),(1,3),(1,2),(2,5),(1,3),(0,0),(1,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(350+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(350+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_375 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(375+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(375+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(375+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_400 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(400+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(400+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(400+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_425 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(425+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(9,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(425+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(425+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_450 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(450+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(0,0),(5,7)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(450+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(450+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_500_0_475 (u : Fin 25) (z : ℕ) (hz : z%500 = 0+1*(475+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(9,12),(2,4),(1,3),(1,2),(2,5),(1,3),(11,13),(1,4)]
  have verify : ∀ v : Fin 25,
    let j := 0+1*(475+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*500) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([123,223,373,473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 0+1*(475+u.val)) (K := 500) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 500; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_500_0 (z : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%500 ∈ ([123,223,373,473] : List ℕ) := by
  let t := (z%500)/1
  have ht : t < 500 := by dsimp [t]; omega
  by_cases h0 : t < 25
  · exact b297779_500_0_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)
  by_cases h25 : t < 50
  · exact b297779_500_0_25 ⟨t-25,by omega⟩ z (by dsimp [t]; omega)
  by_cases h50 : t < 75
  · exact b297779_500_0_50 ⟨t-50,by omega⟩ z (by dsimp [t]; omega)
  by_cases h75 : t < 100
  · exact b297779_500_0_75 ⟨t-75,by omega⟩ z (by dsimp [t]; omega)
  by_cases h100 : t < 125
  · exact b297779_500_0_100 ⟨t-100,by omega⟩ z (by dsimp [t]; omega)
  by_cases h125 : t < 150
  · exact b297779_500_0_125 ⟨t-125,by omega⟩ z (by dsimp [t]; omega)
  by_cases h150 : t < 175
  · exact b297779_500_0_150 ⟨t-150,by omega⟩ z (by dsimp [t]; omega)
  by_cases h175 : t < 200
  · exact b297779_500_0_175 ⟨t-175,by omega⟩ z (by dsimp [t]; omega)
  by_cases h200 : t < 225
  · exact b297779_500_0_200 ⟨t-200,by omega⟩ z (by dsimp [t]; omega)
  by_cases h225 : t < 250
  · exact b297779_500_0_225 ⟨t-225,by omega⟩ z (by dsimp [t]; omega)
  by_cases h250 : t < 275
  · exact b297779_500_0_250 ⟨t-250,by omega⟩ z (by dsimp [t]; omega)
  by_cases h275 : t < 300
  · exact b297779_500_0_275 ⟨t-275,by omega⟩ z (by dsimp [t]; omega)
  by_cases h300 : t < 325
  · exact b297779_500_0_300 ⟨t-300,by omega⟩ z (by dsimp [t]; omega)
  by_cases h325 : t < 350
  · exact b297779_500_0_325 ⟨t-325,by omega⟩ z (by dsimp [t]; omega)
  by_cases h350 : t < 375
  · exact b297779_500_0_350 ⟨t-350,by omega⟩ z (by dsimp [t]; omega)
  by_cases h375 : t < 400
  · exact b297779_500_0_375 ⟨t-375,by omega⟩ z (by dsimp [t]; omega)
  by_cases h400 : t < 425
  · exact b297779_500_0_400 ⟨t-400,by omega⟩ z (by dsimp [t]; omega)
  by_cases h425 : t < 450
  · exact b297779_500_0_425 ⟨t-425,by omega⟩ z (by dsimp [t]; omega)
  by_cases h450 : t < 475
  · exact b297779_500_0_450 ⟨t-450,by omega⟩ z (by dsimp [t]; omega)
  exact b297779_500_0_475 ⟨t-475,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_5000_123_0 (u : Fin 10) (z : ℕ) (hz : z%5000 = 123+500*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,5),(3,7),(4,8),(5,9),(5,9),(1,5),(3,7),(4,8),(5,9),(5,9)]
  have verify : ∀ v : Fin 10,
    let j := 123+500*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*5000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 123+500*(0+u.val)) (K := 5000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 5000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_5000_123 (z : ℕ) (prev : z%500 = 123) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let t := (z%5000)/500
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%5000)%500 = z%500 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_5000_123_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_5000_223_0 (u : Fin 10) (z : ℕ) (hz : z%5000 = 223+500*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([1723,3723] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(13,15),(2,6),(13,15),(0,0),(7,11),(11,15),(2,6),(0,0),(13,15),(7,11)]
  have verify : ∀ v : Fin 10,
    let j := 223+500*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*5000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([1723,3723] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 223+500*(0+u.val)) (K := 5000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 5000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_5000_223 (z : ℕ) (prev : z%500 = 223) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([1723,3723] : List ℕ) := by
  let t := (z%5000)/500
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%5000)%500 = z%500 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_5000_223_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_5000_373_0 (u : Fin 10) (z : ℕ) (hz : z%5000 = 373+500*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(5,9),(5,9),(1,5),(3,7),(4,8),(5,9),(5,9),(1,5),(3,7),(4,8)]
  have verify : ∀ v : Fin 10,
    let j := 373+500*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*5000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 373+500*(0+u.val)) (K := 5000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 5000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_5000_373 (z : ℕ) (prev : z%500 = 373) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([] : List ℕ) := by
  let t := (z%5000)/500
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%5000)%500 = z%500 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_5000_373_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_5000_473_0 (u : Fin 10) (z : ℕ) (hz : z%5000 = 473+500*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([473,1473,2473,3973,4973] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(0,0),(7,11),(0,0),(2,6),(0,0),(11,15),(7,11),(0,0),(2,6),(0,0)]
  have verify : ∀ v : Fin 10,
    let j := 473+500*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*5000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([473,1473,2473,3973,4973] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 473+500*(0+u.val)) (K := 5000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 5000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_5000_473 (z : ℕ) (prev : z%500 = 473) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([473,1473,2473,3973,4973] : List ℕ) := by
  let t := (z%5000)/500
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%5000)%500 = z%500 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_5000_473_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_50000_473_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 473+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(8,13),(9,14),(11,16),(3,8),(4,9),(8,13),(9,14),(12,16),(3,8),(4,9)]
  have verify : ∀ v : Fin 10,
    let j := 473+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 473+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_50000_473 (z : ℕ) (prev : z%5000 = 473) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_50000_473_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_50000_1473_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 1473+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([1473,26473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(0,0),(7,12),(6,11),(2,7),(3,8),(0,0),(7,12),(6,11),(2,7),(3,8)]
  have verify : ∀ v : Fin 10,
    let j := 1473+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([1473,26473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 1473+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_50000_1473 (z : ℕ) (prev : z%5000 = 1473) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([1473,26473] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_50000_1473_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_50000_1723_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 1723+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([11723,16723,36723] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(4,9),(8,13),(0,0),(0,0),(3,8),(4,9),(8,13),(0,0),(11,16),(3,8)]
  have verify : ∀ v : Fin 10,
    let j := 1723+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([11723,16723,36723] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 1723+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_50000_1723 (z : ℕ) (prev : z%5000 = 1723) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([11723,16723,36723] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_50000_1723_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_50000_2473_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 2473+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([7473,32473,37473] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(1,6),(0,0),(11,16),(7,12),(8,13),(1,6),(0,0),(0,0),(7,12),(8,13)]
  have verify : ∀ v : Fin 10,
    let j := 2473+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([7473,32473,37473] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 2473+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_50000_2473 (z : ℕ) (prev : z%5000 = 2473) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([7473,32473,37473] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_50000_2473_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_50000_3723_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 3723+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([18723,43723] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(8,13),(1,6),(9,14),(0,0),(7,12),(8,13),(1,6),(9,14),(0,0),(7,12)]
  have verify : ∀ v : Fin 10,
    let j := 3723+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([18723,43723] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 3723+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_50000_3723 (z : ℕ) (prev : z%5000 = 3723) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([18723,43723] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_50000_3723_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_50000_3973_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 3973+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([38973] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(2,7),(3,8),(11,16),(7,12),(6,11),(2,7),(3,8),(0,0),(7,12),(6,11)]
  have verify : ∀ v : Fin 10,
    let j := 3973+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([38973] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 3973+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_50000_3973 (z : ℕ) (prev : z%5000 = 3973) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([38973] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_50000_3973_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma b297779_50000_4973_0 (u : Fin 10) (z : ℕ) (hz : z%50000 = 4973+5000*(0+u.val)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([19973,24973,44973,49973] : List ℕ) := by
  let ws : Array (ℕ × ℕ) := #[(7,12),(8,13),(1,6),(0,0),(0,0),(7,12),(8,13),(1,6),(0,0),(0,0)]
  have verify : ∀ v : Fin 10,
    let j := 4973+5000*(0+v.val)
    let k := ws[v.val]!.1
    let i := ws[v.val]!.2
    (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(297779+409600*j))^k ∧ 10^(i+2) ∣ 5^k*(409600*50000) ∧ (5*(297779+409600*j))^k / 10^i % 10 = (5*(297779+409600*j))^k / 10^(i+1) % 10) ∨ j ∈ ([19973,24973,44973,49973] : List ℕ) := by decide
  rcases verify u with good|missing
  · left
    apply fromRow (j := 4973+5000*(0+u.val)) (K := 50000) (k := ws[u.val]!.1) (i := ws[u.val]!.2)
    · have b := Nat.mod_le z 50000; omega
    · unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
    · exact good
  · right; rwa [hz]

private lemma b297779_50000_4973 (z : ℕ) (prev : z%5000 = 4973) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%50000 ∈ ([19973,24973,44973,49973] : List ℕ) := by
  let t := (z%50000)/5000
  have ht : t < 10 := by dsimp [t]; omega
  have hrem : (z%50000)%5000 = z%5000 := Nat.mod_mod_of_dvd z (by decide)
  exact b297779_50000_4973_0 ⟨t-0,by omega⟩ z (by dsimp [t]; omega)

private lemma result1488895 (z : ℕ) (clean : z%50000 ∉ ([1473,7473,11723,16723,18723,19973,24973,26473,32473,36723,37473,38973,43723,44973,49973] : List ℕ)) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k) := by
  rcases b297779_500_0 z with done|rest
  · exact done
  have layer : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([473,1473,1723,2473,3723,3973,4973] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
    rcases rest with h|h|h|h
    · rcases b297779_5000_123 z h with hit|remain
      · exact Or.inl hit
      · right; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
    · rcases b297779_5000_223 z h with hit|remain
      · exact Or.inl hit
      · right; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
    · rcases b297779_5000_373 z h with hit|remain
      · exact Or.inl hit
      · right; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
    · rcases b297779_5000_473 z h with hit|remain
      · exact Or.inl hit
      · right; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  rcases layer with hit|rem
  · exact hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rem
  rcases rem with h|h|h|h|h|h|h
  · rcases b297779_50000_473 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b297779_50000_1473 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b297779_50000_1723 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b297779_50000_2473 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b297779_50000_3723 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b297779_50000_3973 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto
  · rcases b297779_50000_4973 z h with hit|remain
    · exact hit
    · exfalso; apply clean; simp only [List.mem_cons,List.not_mem_nil,or_false] at * <;> tauto

theorem point (n : ℕ) (_ : 2 < n)
    (member : n % 2048000 ∈ ([1552895,464895,1488895] : List ℕ))
    (tail₁ : ∀ z, n = 464895+2048000*z → z%50000 ∈ ([8036,15536,20536,28036,33036,40536,45536] : List ℕ) →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((464895+2048000*z)^k))
    (tail₂ : ∀ z, n = 1488895+2048000*z → z%50000 ∈ ([1473,7473,11723,16723,18723,19973,24973,26473,32473,36723,37473,38973,43723,44973,49973] : List ℕ) →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1488895+2048000*z)^k)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h
  · let z := n / 2048000
    have hz : n = 1552895+2048000*z := by have t := Nat.mod_add_div n 2048000; dsimp [z]; omega
    have eq : n = 5*(310579+409600*z) := by omega
    obtain ⟨k,h1,h2,hit⟩ := result1552895 z
    exact ⟨k,h1,h2,by rw [eq]; exact hit⟩
  · let z := n / 2048000
    have hz : n = 464895+2048000*z := by have t := Nat.mod_add_div n 2048000; dsimp [z]; omega
    have eq : n = 5*(92979+409600*z) := by omega
    by_cases rem : z%50000 ∈ ([8036,15536,20536,28036,33036,40536,45536] : List ℕ)
    · obtain ⟨k,h1,h2,hit⟩ := tail₁ z hz rem
      exact ⟨k,h1,h2,by rw [hz]; exact hit⟩
    · obtain ⟨k,h1,h2,hit⟩ := result464895 z rem
      exact ⟨k,h1,h2,by rw [eq]; exact hit⟩
  · let z := n / 2048000
    have hz : n = 1488895+2048000*z := by have t := Nat.mod_add_div n 2048000; dsimp [z]; omega
    have eq : n = 5*(297779+409600*z) := by omega
    by_cases rem : z%50000 ∈ ([1473,7473,11723,16723,18723,19973,24973,26473,32473,36723,37473,38973,43723,44973,49973] : List ℕ)
    · obtain ⟨k,h1,h2,hit⟩ := tail₂ z hz rem
      exact ⟨k,h1,h2,by rw [hz]; exact hit⟩
    · obtain ⟨k,h1,h2,hit⟩ := result1488895 z rem
      exact ⟨k,h1,h2,by rw [eq]; exact hit⟩

end PreviousDigits
