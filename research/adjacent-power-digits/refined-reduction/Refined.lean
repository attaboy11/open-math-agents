import OMAStatements.S_oeis_a217157
import Mathlib
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace A217157Branch
open OMA.S_oeis_a217157

private lemma same_digit {a b i : ℕ} (he : a ≡ b [MOD 10^(i+1)]) :
    a / 10^i % 10 = b / 10^i % 10 := by
  unfold Nat.ModEq at he
  rw [pow_succ] at he
  rw [← Nat.mod_mul_right_div_self a (10^i) 10,
      ← Nat.mod_mul_right_div_self b (10^i) 10, he]


private def checkRow (a K j : ℕ) (w : ℕ × ℕ) : Prop :=
  let k := w.1
  let i := w.2
  1 ≤ k ∧ k ≤ 15 ∧ 10^(i+1) ≤ (5*(a+409600*j))^k ∧ 10^(i+2) ∣ 5^k * (409600*K) ∧
    (5*(a+409600*j))^k / 10^i % 10 = (5*(a+409600*j))^k / 10^(i+1) % 10
private instance (a K j : ℕ) (w : ℕ × ℕ) : Decidable (checkRow a K j w) := by
  unfold checkRow
  infer_instance

private lemma fromRow {a K j z : ℕ} {w : ℕ × ℕ} (order : j ≤ z)
    (hz : z ≡ j [MOD K]) (row : checkRow a K j w) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(a+409600*z))^k) := by
  let k := w.1
  let i := w.2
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

private def arr0a_0 : Array (ℕ × ℕ) := #[(10,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(0,0),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(2,5),(1,3),(15,14),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(10,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(15,14),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(2,5),(1,3),(0,0),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(10,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(0,0),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(2,5),(1,3),(13,14),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(10,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(13,14),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(2,5),(1,3),(0,0),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4)]
private def goodr0a_0 (s : ℕ) : Prop :=
  checkRow 92979 500 (0+1*s) (arr0a_0[s]!) ∨ (0+1*s) ∈ ([36,186,286,436] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0a_0 s) := by unfold goodr0a_0; infer_instance
private lemma br0a_0_0 : ∀ t : Fin 25, goodr0a_0 (0 + t.val) := by decide
private lemma br0a_0_25 : ∀ t : Fin 25, goodr0a_0 (25 + t.val) := by decide
private lemma br0a_0_50 : ∀ t : Fin 25, goodr0a_0 (50 + t.val) := by decide
private lemma br0a_0_75 : ∀ t : Fin 25, goodr0a_0 (75 + t.val) := by decide
private lemma br0a_0_100 : ∀ t : Fin 25, goodr0a_0 (100 + t.val) := by decide
private lemma br0a_0_125 : ∀ t : Fin 25, goodr0a_0 (125 + t.val) := by decide
private lemma br0a_0_150 : ∀ t : Fin 25, goodr0a_0 (150 + t.val) := by decide
private lemma br0a_0_175 : ∀ t : Fin 25, goodr0a_0 (175 + t.val) := by decide
private lemma br0a_0_200 : ∀ t : Fin 25, goodr0a_0 (200 + t.val) := by decide
private lemma br0a_0_225 : ∀ t : Fin 25, goodr0a_0 (225 + t.val) := by decide
private lemma br0a_0_250 : ∀ t : Fin 25, goodr0a_0 (250 + t.val) := by decide
private lemma br0a_0_275 : ∀ t : Fin 25, goodr0a_0 (275 + t.val) := by decide
private lemma br0a_0_300 : ∀ t : Fin 25, goodr0a_0 (300 + t.val) := by decide
private lemma br0a_0_325 : ∀ t : Fin 25, goodr0a_0 (325 + t.val) := by decide
private lemma br0a_0_350 : ∀ t : Fin 25, goodr0a_0 (350 + t.val) := by decide
private lemma br0a_0_375 : ∀ t : Fin 25, goodr0a_0 (375 + t.val) := by decide
private lemma br0a_0_400 : ∀ t : Fin 25, goodr0a_0 (400 + t.val) := by decide
private lemma br0a_0_425 : ∀ t : Fin 25, goodr0a_0 (425 + t.val) := by decide
private lemma br0a_0_450 : ∀ t : Fin 25, goodr0a_0 (450 + t.val) := by decide
private lemma br0a_0_475 : ∀ t : Fin 25, goodr0a_0 (475 + t.val) := by decide
private lemma allr0a_0 (s : ℕ) (h : s < 500) : goodr0a_0 s := by
  by_cases h0 : s < 25
  · have b := br0a_0_0 ⟨s-0,by omega⟩
    have eq : 0+(s-0)=s := by omega
    rwa [eq] at b
  by_cases h25 : s < 50
  · have b := br0a_0_25 ⟨s-25,by omega⟩
    have eq : 25+(s-25)=s := by omega
    rwa [eq] at b
  by_cases h50 : s < 75
  · have b := br0a_0_50 ⟨s-50,by omega⟩
    have eq : 50+(s-50)=s := by omega
    rwa [eq] at b
  by_cases h75 : s < 100
  · have b := br0a_0_75 ⟨s-75,by omega⟩
    have eq : 75+(s-75)=s := by omega
    rwa [eq] at b
  by_cases h100 : s < 125
  · have b := br0a_0_100 ⟨s-100,by omega⟩
    have eq : 100+(s-100)=s := by omega
    rwa [eq] at b
  by_cases h125 : s < 150
  · have b := br0a_0_125 ⟨s-125,by omega⟩
    have eq : 125+(s-125)=s := by omega
    rwa [eq] at b
  by_cases h150 : s < 175
  · have b := br0a_0_150 ⟨s-150,by omega⟩
    have eq : 150+(s-150)=s := by omega
    rwa [eq] at b
  by_cases h175 : s < 200
  · have b := br0a_0_175 ⟨s-175,by omega⟩
    have eq : 175+(s-175)=s := by omega
    rwa [eq] at b
  by_cases h200 : s < 225
  · have b := br0a_0_200 ⟨s-200,by omega⟩
    have eq : 200+(s-200)=s := by omega
    rwa [eq] at b
  by_cases h225 : s < 250
  · have b := br0a_0_225 ⟨s-225,by omega⟩
    have eq : 225+(s-225)=s := by omega
    rwa [eq] at b
  by_cases h250 : s < 275
  · have b := br0a_0_250 ⟨s-250,by omega⟩
    have eq : 250+(s-250)=s := by omega
    rwa [eq] at b
  by_cases h275 : s < 300
  · have b := br0a_0_275 ⟨s-275,by omega⟩
    have eq : 275+(s-275)=s := by omega
    rwa [eq] at b
  by_cases h300 : s < 325
  · have b := br0a_0_300 ⟨s-300,by omega⟩
    have eq : 300+(s-300)=s := by omega
    rwa [eq] at b
  by_cases h325 : s < 350
  · have b := br0a_0_325 ⟨s-325,by omega⟩
    have eq : 325+(s-325)=s := by omega
    rwa [eq] at b
  by_cases h350 : s < 375
  · have b := br0a_0_350 ⟨s-350,by omega⟩
    have eq : 350+(s-350)=s := by omega
    rwa [eq] at b
  by_cases h375 : s < 400
  · have b := br0a_0_375 ⟨s-375,by omega⟩
    have eq : 375+(s-375)=s := by omega
    rwa [eq] at b
  by_cases h400 : s < 425
  · have b := br0a_0_400 ⟨s-400,by omega⟩
    have eq : 400+(s-400)=s := by omega
    rwa [eq] at b
  by_cases h425 : s < 450
  · have b := br0a_0_425 ⟨s-425,by omega⟩
    have eq : 425+(s-425)=s := by omega
    rwa [eq] at b
  by_cases h450 : s < 475
  · have b := br0a_0_450 ⟨s-450,by omega⟩
    have eq : 450+(s-450)=s := by omega
    rwa [eq] at b
  have b := br0a_0_475 ⟨s-475,by omega⟩
  have eq : 475+(s-475)=s := by omega
  rwa [eq] at b

private def arr0b_36 : Array (ℕ × ℕ) := #[(7,11),(0,0),(2,6),(0,0),(11,15),(7,11),(0,0),(2,6),(0,0),(0,0)]
private def goodr0b_36 (s : ℕ) : Prop :=
  checkRow 92979 5000 (36+500*s) (arr0b_36[s]!) ∨ (36+500*s) ∈ ([536,1536,3036,4036,4536] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0b_36 s) := by unfold goodr0b_36; infer_instance
private lemma br0b_36_0 : ∀ t : Fin 10, goodr0b_36 (0 + t.val) := by decide
private lemma allr0b_36 (s : ℕ) (h : s < 10) : goodr0b_36 s := by
  have b := br0b_36_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr0b_186 : Array (ℕ × ℕ) := #[(4,8),(5,9),(5,9),(1,5),(3,7),(4,8),(5,9),(5,9),(1,5),(3,7)]
private def goodr0b_186 (s : ℕ) : Prop :=
  checkRow 92979 5000 (186+500*s) (arr0b_186[s]!) ∨ (186+500*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0b_186 s) := by unfold goodr0b_186; infer_instance
private lemma br0b_186_0 : ∀ t : Fin 10, goodr0b_186 (0 + t.val) := by decide
private lemma allr0b_186 (s : ℕ) (h : s < 10) : goodr0b_186 s := by
  have b := br0b_186_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr0b_286 : Array (ℕ × ℕ) := #[(15,15),(13,15),(7,11),(11,15),(2,6),(13,15),(15,15),(7,11),(15,15),(2,6)]
private def goodr0b_286 (s : ℕ) : Prop :=
  checkRow 92979 5000 (286+500*s) (arr0b_286[s]!) ∨ (286+500*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0b_286 s) := by unfold goodr0b_286; infer_instance
private lemma br0b_286_0 : ∀ t : Fin 10, goodr0b_286 (0 + t.val) := by decide
private lemma allr0b_286 (s : ℕ) (h : s < 10) : goodr0b_286 s := by
  have b := br0b_286_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr0b_436 : Array (ℕ × ℕ) := #[(1,5),(3,7),(4,8),(5,9),(5,9),(1,5),(3,7),(4,8),(5,9),(5,9)]
private def goodr0b_436 (s : ℕ) : Prop :=
  checkRow 92979 5000 (436+500*s) (arr0b_436[s]!) ∨ (436+500*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0b_436 s) := by unfold goodr0b_436; infer_instance
private lemma br0b_436_0 : ∀ t : Fin 10, goodr0b_436 (0 + t.val) := by decide
private lemma allr0b_436 (s : ℕ) (h : s < 10) : goodr0b_436 s := by
  have b := br0b_436_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr0c_536 : Array (ℕ × ℕ) := #[(6,11),(2,7),(3,8),(0,0),(0,0),(6,11),(2,7),(3,8),(0,0),(0,0)]
private def goodr0c_536 (s : ℕ) : Prop :=
  checkRow 92979 50000 (536+5000*s) (arr0c_536[s]!) ∨ (536+5000*s) ∈ ([15536,20536,40536,45536] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0c_536 s) := by unfold goodr0c_536; infer_instance
private lemma br0c_536_0 : ∀ t : Fin 10, goodr0c_536 (0 + t.val) := by decide
private lemma allr0c_536 (s : ℕ) (h : s < 10) : goodr0c_536 s := by
  have b := br0c_536_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr0c_1536 : Array (ℕ × ℕ) := #[(9,14),(11,16),(8,13),(1,6),(12,16),(9,14),(12,16),(8,13),(1,6),(12,16)]
private def goodr0c_1536 (s : ℕ) : Prop :=
  checkRow 92979 50000 (1536+5000*s) (arr0c_1536[s]!) ∨ (1536+5000*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0c_1536 s) := by unfold goodr0c_1536; infer_instance
private lemma br0c_1536_0 : ∀ t : Fin 10, goodr0c_1536 (0 + t.val) := by decide
private lemma allr0c_1536 (s : ℕ) (h : s < 10) : goodr0c_1536 s := by
  have b := br0c_1536_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr0c_3036 : Array (ℕ × ℕ) := #[(11,16),(0,0),(6,11),(2,7),(3,8),(0,0),(0,0),(6,11),(2,7),(3,8)]
private def goodr0c_3036 (s : ℕ) : Prop :=
  checkRow 92979 50000 (3036+5000*s) (arr0c_3036[s]!) ∨ (3036+5000*s) ∈ ([8036,28036,33036] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0c_3036 s) := by unfold goodr0c_3036; infer_instance
private lemma br0c_3036_0 : ∀ t : Fin 10, goodr0c_3036 (0 + t.val) := by decide
private lemma allr0c_3036 (s : ℕ) (h : s < 10) : goodr0c_3036 s := by
  have b := br0c_3036_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr0c_4036 : Array (ℕ × ℕ) := #[(1,6),(12,16),(9,14),(12,16),(8,13),(1,6),(12,16),(9,14),(12,16),(8,13)]
private def goodr0c_4036 (s : ℕ) : Prop :=
  checkRow 92979 50000 (4036+5000*s) (arr0c_4036[s]!) ∨ (4036+5000*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0c_4036 s) := by unfold goodr0c_4036; infer_instance
private lemma br0c_4036_0 : ∀ t : Fin 10, goodr0c_4036 (0 + t.val) := by decide
private lemma allr0c_4036 (s : ℕ) (h : s < 10) : goodr0c_4036 s := by
  have b := br0c_4036_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr0c_4536 : Array (ℕ × ℕ) := #[(3,8),(4,9),(8,13),(10,15),(7,12),(3,8),(4,9),(8,13),(10,15),(7,12)]
private def goodr0c_4536 (s : ℕ) : Prop :=
  checkRow 92979 50000 (4536+5000*s) (arr0c_4536[s]!) ∨ (4536+5000*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr0c_4536 s) := by unfold goodr0c_4536; infer_instance
private lemma br0c_4536_0 : ∀ t : Fin 10, goodr0c_4536 (0 + t.val) := by decide
private lemma allr0c_4536 (s : ℕ) (h : s < 10) : goodr0c_4536 s := by
  have b := br0c_4536_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

/-- The remaining indices for the 464895 progression after three lifts. -/
def survivors464895 : List ℕ := [8036,15536,20536,28036,33036,40536,45536]

theorem lift464895 (z : ℕ)
    (clean : z % 50000 ∉ survivors464895) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k) := by
  have h0 := allr0a_0 (z%500) (Nat.mod_lt _ (by decide))
  rcases h0 with H|rem0
  · apply fromRow (Nat.mod_le _ _) (j := z%500) (K := 500) (by simp [Nat.ModEq])
    simpa using H
  have layer : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92979+409600*z))^k)) ∨ z%5000 ∈ ([536,1536,3036,4036,4536] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, zero_add, one_mul] at rem0
    rcases rem0 with h|h|h|h
    · have eq : 36+500*((z%5000)/500) = z%5000 := by omega
      have v := allr0b_36 ((z%5000)/500) (by omega)
      dsimp only [goodr0b_36] at v
      rw [eq] at v
      rcases v with H|bad
      · left; exact fromRow (Nat.mod_le _ _) (j := z%5000) (K := 5000) (by simp [Nat.ModEq]) H
      · right; simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
    · have eq : 186+500*((z%5000)/500) = z%5000 := by omega
      have v := allr0b_186 ((z%5000)/500) (by omega)
      dsimp only [goodr0b_186] at v
      rw [eq] at v
      rcases v with H|bad
      · left; exact fromRow (Nat.mod_le _ _) (j := z%5000) (K := 5000) (by simp [Nat.ModEq]) H
      · right; simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
    · have eq : 286+500*((z%5000)/500) = z%5000 := by omega
      have v := allr0b_286 ((z%5000)/500) (by omega)
      dsimp only [goodr0b_286] at v
      rw [eq] at v
      rcases v with H|bad
      · left; exact fromRow (Nat.mod_le _ _) (j := z%5000) (K := 5000) (by simp [Nat.ModEq]) H
      · right; simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
    · have eq : 436+500*((z%5000)/500) = z%5000 := by omega
      have v := allr0b_436 ((z%5000)/500) (by omega)
      dsimp only [goodr0b_436] at v
      rw [eq] at v
      rcases v with H|bad
      · left; exact fromRow (Nat.mod_le _ _) (j := z%5000) (K := 5000) (by simp [Nat.ModEq]) H
      · right; simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  rcases layer with H|rem1
  · exact H
  simp only [List.mem_cons, List.not_mem_nil, or_false, zero_add, one_mul] at rem1
  rcases rem1 with h|h|h|h|h
  · have eq : 536+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr0c_536 ((z%50000)/5000) (by omega)
    dsimp only [goodr0c_536] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors464895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 1536+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr0c_1536 ((z%50000)/5000) (by omega)
    dsimp only [goodr0c_1536] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors464895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 3036+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr0c_3036 ((z%50000)/5000) (by omega)
    dsimp only [goodr0c_3036] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors464895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 4036+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr0c_4036 ((z%50000)/5000) (by omega)
    dsimp only [goodr0c_4036] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors464895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 4536+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr0c_4536 ((z%50000)/5000) (by omega)
    dsimp only [goodr0c_4536] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors464895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto

theorem class464895 (n : ℕ) (res : n % 2048000 = 464895)
  (clean : n / 2048000 % 50000 ∉ survivors464895) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let z := n/2048000
  have repr : n = 5*(92979+409600*z) := by have := Nat.mod_add_div n 2048000; dsimp [z]; omega
  obtain ⟨k,h1,h2,h3⟩ := lift464895 z clean
  exact ⟨k,h1,h2,by rw [repr]; exact h3⟩

private def arr1a_0 : Array (ℕ × ℕ) := #[(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(9,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(11,13),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(9,12),(2,4),(1,3),(1,2),(2,5),(1,3),(0,0),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(9,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(0,0),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(9,12),(2,4),(1,3),(1,2),(2,5),(1,3),(11,13),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(9,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(11,13),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(9,12),(2,4),(1,3),(1,2),(2,5),(1,3),(0,0),(1,4),(1,2),(3,4),(3,5),(7,9),(2,4),(1,2),(1,4),(6,9),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(7,9),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(10,12),(9,11),(5,7),(1,2),(3,4),(6,9),(1,4),(1,3),(1,2),(3,4),(1,3),(7,10),(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),(9,12),(7,10),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(9,11),(5,7),(1,2),(3,4),(10,12),(2,4),(1,3),(1,2),(3,4),(1,3),(0,0),(5,7),(1,2),(1,4),(3,5),(7,9),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,11),(5,7),(1,2),(3,4),(9,12),(2,4),(1,3),(1,2),(2,5),(1,3),(11,13),(1,4)]
private def goodr1a_0 (s : ℕ) : Prop :=
  checkRow 297779 500 (0+1*s) (arr1a_0[s]!) ∨ (0+1*s) ∈ ([123,223,373,473] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1a_0 s) := by unfold goodr1a_0; infer_instance
private lemma br1a_0_0 : ∀ t : Fin 25, goodr1a_0 (0 + t.val) := by decide
private lemma br1a_0_25 : ∀ t : Fin 25, goodr1a_0 (25 + t.val) := by decide
private lemma br1a_0_50 : ∀ t : Fin 25, goodr1a_0 (50 + t.val) := by decide
private lemma br1a_0_75 : ∀ t : Fin 25, goodr1a_0 (75 + t.val) := by decide
private lemma br1a_0_100 : ∀ t : Fin 25, goodr1a_0 (100 + t.val) := by decide
private lemma br1a_0_125 : ∀ t : Fin 25, goodr1a_0 (125 + t.val) := by decide
private lemma br1a_0_150 : ∀ t : Fin 25, goodr1a_0 (150 + t.val) := by decide
private lemma br1a_0_175 : ∀ t : Fin 25, goodr1a_0 (175 + t.val) := by decide
private lemma br1a_0_200 : ∀ t : Fin 25, goodr1a_0 (200 + t.val) := by decide
private lemma br1a_0_225 : ∀ t : Fin 25, goodr1a_0 (225 + t.val) := by decide
private lemma br1a_0_250 : ∀ t : Fin 25, goodr1a_0 (250 + t.val) := by decide
private lemma br1a_0_275 : ∀ t : Fin 25, goodr1a_0 (275 + t.val) := by decide
private lemma br1a_0_300 : ∀ t : Fin 25, goodr1a_0 (300 + t.val) := by decide
private lemma br1a_0_325 : ∀ t : Fin 25, goodr1a_0 (325 + t.val) := by decide
private lemma br1a_0_350 : ∀ t : Fin 25, goodr1a_0 (350 + t.val) := by decide
private lemma br1a_0_375 : ∀ t : Fin 25, goodr1a_0 (375 + t.val) := by decide
private lemma br1a_0_400 : ∀ t : Fin 25, goodr1a_0 (400 + t.val) := by decide
private lemma br1a_0_425 : ∀ t : Fin 25, goodr1a_0 (425 + t.val) := by decide
private lemma br1a_0_450 : ∀ t : Fin 25, goodr1a_0 (450 + t.val) := by decide
private lemma br1a_0_475 : ∀ t : Fin 25, goodr1a_0 (475 + t.val) := by decide
private lemma allr1a_0 (s : ℕ) (h : s < 500) : goodr1a_0 s := by
  by_cases h0 : s < 25
  · have b := br1a_0_0 ⟨s-0,by omega⟩
    have eq : 0+(s-0)=s := by omega
    rwa [eq] at b
  by_cases h25 : s < 50
  · have b := br1a_0_25 ⟨s-25,by omega⟩
    have eq : 25+(s-25)=s := by omega
    rwa [eq] at b
  by_cases h50 : s < 75
  · have b := br1a_0_50 ⟨s-50,by omega⟩
    have eq : 50+(s-50)=s := by omega
    rwa [eq] at b
  by_cases h75 : s < 100
  · have b := br1a_0_75 ⟨s-75,by omega⟩
    have eq : 75+(s-75)=s := by omega
    rwa [eq] at b
  by_cases h100 : s < 125
  · have b := br1a_0_100 ⟨s-100,by omega⟩
    have eq : 100+(s-100)=s := by omega
    rwa [eq] at b
  by_cases h125 : s < 150
  · have b := br1a_0_125 ⟨s-125,by omega⟩
    have eq : 125+(s-125)=s := by omega
    rwa [eq] at b
  by_cases h150 : s < 175
  · have b := br1a_0_150 ⟨s-150,by omega⟩
    have eq : 150+(s-150)=s := by omega
    rwa [eq] at b
  by_cases h175 : s < 200
  · have b := br1a_0_175 ⟨s-175,by omega⟩
    have eq : 175+(s-175)=s := by omega
    rwa [eq] at b
  by_cases h200 : s < 225
  · have b := br1a_0_200 ⟨s-200,by omega⟩
    have eq : 200+(s-200)=s := by omega
    rwa [eq] at b
  by_cases h225 : s < 250
  · have b := br1a_0_225 ⟨s-225,by omega⟩
    have eq : 225+(s-225)=s := by omega
    rwa [eq] at b
  by_cases h250 : s < 275
  · have b := br1a_0_250 ⟨s-250,by omega⟩
    have eq : 250+(s-250)=s := by omega
    rwa [eq] at b
  by_cases h275 : s < 300
  · have b := br1a_0_275 ⟨s-275,by omega⟩
    have eq : 275+(s-275)=s := by omega
    rwa [eq] at b
  by_cases h300 : s < 325
  · have b := br1a_0_300 ⟨s-300,by omega⟩
    have eq : 300+(s-300)=s := by omega
    rwa [eq] at b
  by_cases h325 : s < 350
  · have b := br1a_0_325 ⟨s-325,by omega⟩
    have eq : 325+(s-325)=s := by omega
    rwa [eq] at b
  by_cases h350 : s < 375
  · have b := br1a_0_350 ⟨s-350,by omega⟩
    have eq : 350+(s-350)=s := by omega
    rwa [eq] at b
  by_cases h375 : s < 400
  · have b := br1a_0_375 ⟨s-375,by omega⟩
    have eq : 375+(s-375)=s := by omega
    rwa [eq] at b
  by_cases h400 : s < 425
  · have b := br1a_0_400 ⟨s-400,by omega⟩
    have eq : 400+(s-400)=s := by omega
    rwa [eq] at b
  by_cases h425 : s < 450
  · have b := br1a_0_425 ⟨s-425,by omega⟩
    have eq : 425+(s-425)=s := by omega
    rwa [eq] at b
  by_cases h450 : s < 475
  · have b := br1a_0_450 ⟨s-450,by omega⟩
    have eq : 450+(s-450)=s := by omega
    rwa [eq] at b
  have b := br1a_0_475 ⟨s-475,by omega⟩
  have eq : 475+(s-475)=s := by omega
  rwa [eq] at b

private def arr1b_123 : Array (ℕ × ℕ) := #[(1,5),(3,7),(4,8),(5,9),(5,9),(1,5),(3,7),(4,8),(5,9),(5,9)]
private def goodr1b_123 (s : ℕ) : Prop :=
  checkRow 297779 5000 (123+500*s) (arr1b_123[s]!) ∨ (123+500*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1b_123 s) := by unfold goodr1b_123; infer_instance
private lemma br1b_123_0 : ∀ t : Fin 10, goodr1b_123 (0 + t.val) := by decide
private lemma allr1b_123 (s : ℕ) (h : s < 10) : goodr1b_123 s := by
  have b := br1b_123_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1b_223 : Array (ℕ × ℕ) := #[(13,15),(2,6),(13,15),(0,0),(7,11),(11,15),(2,6),(0,0),(13,15),(7,11)]
private def goodr1b_223 (s : ℕ) : Prop :=
  checkRow 297779 5000 (223+500*s) (arr1b_223[s]!) ∨ (223+500*s) ∈ ([1723,3723] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1b_223 s) := by unfold goodr1b_223; infer_instance
private lemma br1b_223_0 : ∀ t : Fin 10, goodr1b_223 (0 + t.val) := by decide
private lemma allr1b_223 (s : ℕ) (h : s < 10) : goodr1b_223 s := by
  have b := br1b_223_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1b_373 : Array (ℕ × ℕ) := #[(5,9),(5,9),(1,5),(3,7),(4,8),(5,9),(5,9),(1,5),(3,7),(4,8)]
private def goodr1b_373 (s : ℕ) : Prop :=
  checkRow 297779 5000 (373+500*s) (arr1b_373[s]!) ∨ (373+500*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1b_373 s) := by unfold goodr1b_373; infer_instance
private lemma br1b_373_0 : ∀ t : Fin 10, goodr1b_373 (0 + t.val) := by decide
private lemma allr1b_373 (s : ℕ) (h : s < 10) : goodr1b_373 s := by
  have b := br1b_373_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1b_473 : Array (ℕ × ℕ) := #[(0,0),(7,11),(0,0),(2,6),(0,0),(11,15),(7,11),(0,0),(2,6),(0,0)]
private def goodr1b_473 (s : ℕ) : Prop :=
  checkRow 297779 5000 (473+500*s) (arr1b_473[s]!) ∨ (473+500*s) ∈ ([473,1473,2473,3973,4973] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1b_473 s) := by unfold goodr1b_473; infer_instance
private lemma br1b_473_0 : ∀ t : Fin 10, goodr1b_473 (0 + t.val) := by decide
private lemma allr1b_473 (s : ℕ) (h : s < 10) : goodr1b_473 s := by
  have b := br1b_473_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1c_473 : Array (ℕ × ℕ) := #[(8,13),(9,14),(11,16),(3,8),(4,9),(8,13),(9,14),(12,16),(3,8),(4,9)]
private def goodr1c_473 (s : ℕ) : Prop :=
  checkRow 297779 50000 (473+5000*s) (arr1c_473[s]!) ∨ (473+5000*s) ∈ ([] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1c_473 s) := by unfold goodr1c_473; infer_instance
private lemma br1c_473_0 : ∀ t : Fin 10, goodr1c_473 (0 + t.val) := by decide
private lemma allr1c_473 (s : ℕ) (h : s < 10) : goodr1c_473 s := by
  have b := br1c_473_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1c_1473 : Array (ℕ × ℕ) := #[(0,0),(7,12),(6,11),(2,7),(3,8),(0,0),(7,12),(6,11),(2,7),(3,8)]
private def goodr1c_1473 (s : ℕ) : Prop :=
  checkRow 297779 50000 (1473+5000*s) (arr1c_1473[s]!) ∨ (1473+5000*s) ∈ ([1473,26473] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1c_1473 s) := by unfold goodr1c_1473; infer_instance
private lemma br1c_1473_0 : ∀ t : Fin 10, goodr1c_1473 (0 + t.val) := by decide
private lemma allr1c_1473 (s : ℕ) (h : s < 10) : goodr1c_1473 s := by
  have b := br1c_1473_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1c_1723 : Array (ℕ × ℕ) := #[(4,9),(8,13),(0,0),(0,0),(3,8),(4,9),(8,13),(0,0),(11,16),(3,8)]
private def goodr1c_1723 (s : ℕ) : Prop :=
  checkRow 297779 50000 (1723+5000*s) (arr1c_1723[s]!) ∨ (1723+5000*s) ∈ ([11723,16723,36723] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1c_1723 s) := by unfold goodr1c_1723; infer_instance
private lemma br1c_1723_0 : ∀ t : Fin 10, goodr1c_1723 (0 + t.val) := by decide
private lemma allr1c_1723 (s : ℕ) (h : s < 10) : goodr1c_1723 s := by
  have b := br1c_1723_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1c_2473 : Array (ℕ × ℕ) := #[(1,6),(0,0),(11,16),(7,12),(8,13),(1,6),(0,0),(0,0),(7,12),(8,13)]
private def goodr1c_2473 (s : ℕ) : Prop :=
  checkRow 297779 50000 (2473+5000*s) (arr1c_2473[s]!) ∨ (2473+5000*s) ∈ ([7473,32473,37473] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1c_2473 s) := by unfold goodr1c_2473; infer_instance
private lemma br1c_2473_0 : ∀ t : Fin 10, goodr1c_2473 (0 + t.val) := by decide
private lemma allr1c_2473 (s : ℕ) (h : s < 10) : goodr1c_2473 s := by
  have b := br1c_2473_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1c_3723 : Array (ℕ × ℕ) := #[(8,13),(1,6),(9,14),(0,0),(7,12),(8,13),(1,6),(9,14),(0,0),(7,12)]
private def goodr1c_3723 (s : ℕ) : Prop :=
  checkRow 297779 50000 (3723+5000*s) (arr1c_3723[s]!) ∨ (3723+5000*s) ∈ ([18723,43723] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1c_3723 s) := by unfold goodr1c_3723; infer_instance
private lemma br1c_3723_0 : ∀ t : Fin 10, goodr1c_3723 (0 + t.val) := by decide
private lemma allr1c_3723 (s : ℕ) (h : s < 10) : goodr1c_3723 s := by
  have b := br1c_3723_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1c_3973 : Array (ℕ × ℕ) := #[(2,7),(3,8),(11,16),(7,12),(6,11),(2,7),(3,8),(0,0),(7,12),(6,11)]
private def goodr1c_3973 (s : ℕ) : Prop :=
  checkRow 297779 50000 (3973+5000*s) (arr1c_3973[s]!) ∨ (3973+5000*s) ∈ ([38973] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1c_3973 s) := by unfold goodr1c_3973; infer_instance
private lemma br1c_3973_0 : ∀ t : Fin 10, goodr1c_3973 (0 + t.val) := by decide
private lemma allr1c_3973 (s : ℕ) (h : s < 10) : goodr1c_3973 s := by
  have b := br1c_3973_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

private def arr1c_4973 : Array (ℕ × ℕ) := #[(7,12),(8,13),(1,6),(0,0),(0,0),(7,12),(8,13),(1,6),(0,0),(0,0)]
private def goodr1c_4973 (s : ℕ) : Prop :=
  checkRow 297779 50000 (4973+5000*s) (arr1c_4973[s]!) ∨ (4973+5000*s) ∈ ([19973,24973,44973,49973] : List ℕ)
private instance (s : ℕ) : Decidable (goodr1c_4973 s) := by unfold goodr1c_4973; infer_instance
private lemma br1c_4973_0 : ∀ t : Fin 10, goodr1c_4973 (0 + t.val) := by decide
private lemma allr1c_4973 (s : ℕ) (h : s < 10) : goodr1c_4973 s := by
  have b := br1c_4973_0 ⟨s-0,by omega⟩
  have eq : 0+(s-0)=s := by omega
  rwa [eq] at b

/-- The remaining indices for the 1488895 progression after three lifts. -/
def survivors1488895 : List ℕ := [1473,7473,11723,16723,18723,19973,24973,26473,32473,36723,37473,38973,43723,44973,49973]

theorem lift1488895 (z : ℕ)
    (clean : z % 50000 ∉ survivors1488895) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k) := by
  have h0 := allr1a_0 (z%500) (Nat.mod_lt _ (by decide))
  rcases h0 with H|rem0
  · apply fromRow (Nat.mod_le _ _) (j := z%500) (K := 500) (by simp [Nat.ModEq])
    simpa using H
  have layer : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297779+409600*z))^k)) ∨ z%5000 ∈ ([473,1473,1723,2473,3723,3973,4973] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, zero_add, one_mul] at rem0
    rcases rem0 with h|h|h|h
    · have eq : 123+500*((z%5000)/500) = z%5000 := by omega
      have v := allr1b_123 ((z%5000)/500) (by omega)
      dsimp only [goodr1b_123] at v
      rw [eq] at v
      rcases v with H|bad
      · left; exact fromRow (Nat.mod_le _ _) (j := z%5000) (K := 5000) (by simp [Nat.ModEq]) H
      · right; simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
    · have eq : 223+500*((z%5000)/500) = z%5000 := by omega
      have v := allr1b_223 ((z%5000)/500) (by omega)
      dsimp only [goodr1b_223] at v
      rw [eq] at v
      rcases v with H|bad
      · left; exact fromRow (Nat.mod_le _ _) (j := z%5000) (K := 5000) (by simp [Nat.ModEq]) H
      · right; simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
    · have eq : 373+500*((z%5000)/500) = z%5000 := by omega
      have v := allr1b_373 ((z%5000)/500) (by omega)
      dsimp only [goodr1b_373] at v
      rw [eq] at v
      rcases v with H|bad
      · left; exact fromRow (Nat.mod_le _ _) (j := z%5000) (K := 5000) (by simp [Nat.ModEq]) H
      · right; simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
    · have eq : 473+500*((z%5000)/500) = z%5000 := by omega
      have v := allr1b_473 ((z%5000)/500) (by omega)
      dsimp only [goodr1b_473] at v
      rw [eq] at v
      rcases v with H|bad
      · left; exact fromRow (Nat.mod_le _ _) (j := z%5000) (K := 5000) (by simp [Nat.ModEq]) H
      · right; simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  rcases layer with H|rem1
  · exact H
  simp only [List.mem_cons, List.not_mem_nil, or_false, zero_add, one_mul] at rem1
  rcases rem1 with h|h|h|h|h|h|h
  · have eq : 473+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr1c_473 ((z%50000)/5000) (by omega)
    dsimp only [goodr1c_473] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors1488895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 1473+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr1c_1473 ((z%50000)/5000) (by omega)
    dsimp only [goodr1c_1473] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors1488895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 1723+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr1c_1723 ((z%50000)/5000) (by omega)
    dsimp only [goodr1c_1723] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors1488895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 2473+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr1c_2473 ((z%50000)/5000) (by omega)
    dsimp only [goodr1c_2473] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors1488895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 3723+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr1c_3723 ((z%50000)/5000) (by omega)
    dsimp only [goodr1c_3723] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors1488895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 3973+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr1c_3973 ((z%50000)/5000) (by omega)
    dsimp only [goodr1c_3973] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors1488895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto
  · have eq : 4973+5000*((z%50000)/5000) = z%50000 := by omega
    have v := allr1c_4973 ((z%50000)/5000) (by omega)
    dsimp only [goodr1c_4973] at v
    rw [eq] at v
    rcases v with H|bad
    · exact fromRow (Nat.mod_le _ _) (j := z%50000) (K := 50000) (by simp [Nat.ModEq]) H
    · exfalso; apply clean; simp only [survivors1488895, List.mem_cons, List.not_mem_nil, or_false] at * <;> tauto

theorem class1488895 (n : ℕ) (res : n % 2048000 = 1488895)
  (clean : n / 2048000 % 50000 ∉ survivors1488895) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let z := n/2048000
  have repr : n = 5*(297779+409600*z) := by have := Nat.mod_add_div n 2048000; dsimp [z]; omega
  obtain ⟨k,h1,h2,h3⟩ := lift1488895 z clean
  exact ⟨k,h1,h2,by rw [repr]; exact h3⟩

end A217157Branch
#print axioms A217157Branch.class464895
#print axioms A217157Branch.class1488895
