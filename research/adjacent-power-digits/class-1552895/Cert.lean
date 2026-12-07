import OMAStatements.S_oeis_a217157
import Mathlib
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace A217157Branch
open OMA.S_oeis_a217157

private def table : Array (ℕ × ℕ) := #[
(1,4),(1,3),(1,2),(3,4),(1,3),(7,9),(2,5),(1,2),
(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),
(4,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),
(12,14),(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),
(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),
(3,5),(5,7),(1,2),(2,4),(1,4),(6,9),(5,7),(1,2),
(3,4),(8,11),(2,4),(1,3),(1,2),(3,4),(1,3),(7,9),
(5,7),(1,2),(1,4),(3,5),(5,8),(2,4),(1,2),(3,4),
(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),(9,10),(5,7),
(1,2),(3,4),(12,14),(2,4),(1,3),(1,2),(2,5),(1,3),
(6,9),(1,4),(1,2),(3,4),(3,5),(5,8),(2,4),(1,2),
(1,4),(8,10),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),
(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),
(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),(5,8),(1,4),
(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(5,8),
(9,10),(5,7),(1,2),(3,4),(12,14),(1,4),(1,3),(1,2),
(3,4),(1,3),(7,9),(2,5),(1,2),(2,5),(3,5),(4,7),
(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),(1,2),(2,4),
(5,8),(9,10),(5,7),(1,2),(3,4),(11,14),(2,4),(1,3),
(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),(3,4),(3,5),
(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),(5,7),(1,2),
(2,4),(1,4),(6,9),(5,7),(1,2),(3,4),(8,11),(2,4),
(1,3),(1,2),(3,4),(1,3),(7,9),(5,7),(1,2),(1,4),
(3,5),(5,8),(2,4),(1,2),(3,4),(8,10),(3,5),(5,7),
(1,2),(2,4),(2,5),(9,10),(5,7),(1,2),(3,4),(12,14),
(2,4),(1,3),(1,2),(2,5),(1,3),(6,9),(1,4),(1,2),
(3,4),(3,5),(5,8),(2,4),(1,2),(1,4),(8,10),(3,5),
(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),(1,2),(3,4),
(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),(2,5),(5,7),
(1,2),(3,4),(3,5),(5,8),(1,4),(1,2),(3,4),(8,10),
(3,5),(5,7),(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),
(3,4),(12,14),(1,4),(1,3),(1,2),(3,4),(1,3),(7,9),
(2,5),(1,2),(2,5),(3,5),(4,7),(2,4),(1,2),(3,4),
(1,4),(3,5),(4,7),(1,2),(2,4),(5,8),(9,10),(5,7),
(1,2),(3,4),(12,14),(2,4),(1,3),(1,2),(3,4),(1,3),
(1,4),(5,7),(1,2),(3,4),(3,5),(2,5),(2,4),(1,2),
(3,4),(3,6),(3,5),(5,7),(1,2),(2,4),(1,4),(6,9),
(5,7),(1,2),(3,4),(8,11),(2,4),(1,3),(1,2),(3,4),
(1,3),(7,9),(5,7),(1,2),(1,4),(3,5),(5,8),(2,4),
(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(2,5),
(9,10),(5,7),(1,2),(3,4),(12,14),(2,4),(1,3),(1,2),
(2,5),(1,3),(6,9),(1,4),(1,2),(3,4),(3,5),(5,8),
(2,4),(1,2),(1,4),(8,10),(3,5),(5,7),(1,2),(2,4),
(4,7),(1,4),(5,7),(1,2),(3,4),(3,6),(2,4),(1,3),
(1,2),(3,4),(1,3),(2,5),(5,7),(1,2),(3,4),(3,5),
(5,8),(1,4),(1,2),(3,4),(8,10),(3,5),(5,7),(1,2),
(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14),(1,4),
(1,3),(1,2),(3,4),(1,3),(7,9),(2,5),(1,2),(2,5),
(3,5),(4,7),(2,4),(1,2),(3,4),(1,4),(3,5),(4,7),
(1,2),(2,4),(5,8),(9,10),(5,7),(1,2),(3,4),(12,14),
(2,4),(1,3),(1,2),(3,4),(1,3),(1,4),(5,7),(1,2),
(3,4),(3,5),(2,5),(2,4),(1,2),(3,4),(3,6),(3,5),
(5,7),(1,2),(2,4),(1,4),(6,9),(5,7),(1,2),(3,4),
(8,11),(2,4),(1,3),(1,2),(3,4),(1,3),(7,9),(5,7),
(1,2),(1,4),(3,5),(5,8),(2,4),(1,2),(3,4),(8,10),
(3,5),(5,7),(1,2),(2,4),(2,5),(9,10),(5,7),(1,2),
(3,4),(12,14),(2,4),(1,3),(1,2),(2,5),(1,3),(6,9),
(1,4),(1,2),(3,4),(3,5),(5,8),(2,4),(1,2),(1,4),
(8,10),(3,5),(5,7),(1,2),(2,4),(4,7),(1,4),(5,7),
(1,2),(3,4),(3,6),(2,4),(1,3),(1,2),(3,4),(1,3),
(2,5),(5,7),(1,2),(3,4),(3,5),(5,8),(1,4),(1,2),
(3,4),(8,10),(3,5),(5,7),(1,2),(2,4),(5,8),(9,10),
(5,7),(1,2),(3,4),(12,14)]

private def Good (j : ℕ) : Prop :=
  let k := (table[j]!).1
  let i := (table[j]!).2
  let v := 310579 + 409600 * j
  1 ≤ k ∧ k ≤ 15 ∧ i + 1 ≤ k * 6 ∧ 10^(i+2) ∣ 5^k * 204800000 ∧
    (5 * v)^k / 10^i % 10 = (5 * v)^k / 10^(i+1) % 10
private instance (j : ℕ) : Decidable (Good j) := by unfold Good; infer_instance
private lemma block0 : ∀ j : Fin 25, Good (0 + j.val) := by decide
private lemma block25 : ∀ j : Fin 25, Good (25 + j.val) := by decide
private lemma block50 : ∀ j : Fin 25, Good (50 + j.val) := by decide
private lemma block75 : ∀ j : Fin 25, Good (75 + j.val) := by decide
private lemma block100 : ∀ j : Fin 25, Good (100 + j.val) := by decide
private lemma block125 : ∀ j : Fin 25, Good (125 + j.val) := by decide
private lemma block150 : ∀ j : Fin 25, Good (150 + j.val) := by decide
private lemma block175 : ∀ j : Fin 25, Good (175 + j.val) := by decide
private lemma block200 : ∀ j : Fin 25, Good (200 + j.val) := by decide
private lemma block225 : ∀ j : Fin 25, Good (225 + j.val) := by decide
private lemma block250 : ∀ j : Fin 25, Good (250 + j.val) := by decide
private lemma block275 : ∀ j : Fin 25, Good (275 + j.val) := by decide
private lemma block300 : ∀ j : Fin 25, Good (300 + j.val) := by decide
private lemma block325 : ∀ j : Fin 25, Good (325 + j.val) := by decide
private lemma block350 : ∀ j : Fin 25, Good (350 + j.val) := by decide
private lemma block375 : ∀ j : Fin 25, Good (375 + j.val) := by decide
private lemma block400 : ∀ j : Fin 25, Good (400 + j.val) := by decide
private lemma block425 : ∀ j : Fin 25, Good (425 + j.val) := by decide
private lemma block450 : ∀ j : Fin 25, Good (450 + j.val) := by decide
private lemma block475 : ∀ j : Fin 25, Good (475 + j.val) := by decide

private lemma allGood (j : ℕ) (bound : j < 500) : Good j := by
  by_cases h0 : j < 25
  · have b := block0 ⟨j-0,by omega⟩
    have eq : 0+(j-0)=j := by omega
    rwa [eq] at b
  by_cases h25 : j < 50
  · have b := block25 ⟨j-25,by omega⟩
    have eq : 25+(j-25)=j := by omega
    rwa [eq] at b
  by_cases h50 : j < 75
  · have b := block50 ⟨j-50,by omega⟩
    have eq : 50+(j-50)=j := by omega
    rwa [eq] at b
  by_cases h75 : j < 100
  · have b := block75 ⟨j-75,by omega⟩
    have eq : 75+(j-75)=j := by omega
    rwa [eq] at b
  by_cases h100 : j < 125
  · have b := block100 ⟨j-100,by omega⟩
    have eq : 100+(j-100)=j := by omega
    rwa [eq] at b
  by_cases h125 : j < 150
  · have b := block125 ⟨j-125,by omega⟩
    have eq : 125+(j-125)=j := by omega
    rwa [eq] at b
  by_cases h150 : j < 175
  · have b := block150 ⟨j-150,by omega⟩
    have eq : 150+(j-150)=j := by omega
    rwa [eq] at b
  by_cases h175 : j < 200
  · have b := block175 ⟨j-175,by omega⟩
    have eq : 175+(j-175)=j := by omega
    rwa [eq] at b
  by_cases h200 : j < 225
  · have b := block200 ⟨j-200,by omega⟩
    have eq : 200+(j-200)=j := by omega
    rwa [eq] at b
  by_cases h225 : j < 250
  · have b := block225 ⟨j-225,by omega⟩
    have eq : 225+(j-225)=j := by omega
    rwa [eq] at b
  by_cases h250 : j < 275
  · have b := block250 ⟨j-250,by omega⟩
    have eq : 250+(j-250)=j := by omega
    rwa [eq] at b
  by_cases h275 : j < 300
  · have b := block275 ⟨j-275,by omega⟩
    have eq : 275+(j-275)=j := by omega
    rwa [eq] at b
  by_cases h300 : j < 325
  · have b := block300 ⟨j-300,by omega⟩
    have eq : 300+(j-300)=j := by omega
    rwa [eq] at b
  by_cases h325 : j < 350
  · have b := block325 ⟨j-325,by omega⟩
    have eq : 325+(j-325)=j := by omega
    rwa [eq] at b
  by_cases h350 : j < 375
  · have b := block350 ⟨j-350,by omega⟩
    have eq : 350+(j-350)=j := by omega
    rwa [eq] at b
  by_cases h375 : j < 400
  · have b := block375 ⟨j-375,by omega⟩
    have eq : 375+(j-375)=j := by omega
    rwa [eq] at b
  by_cases h400 : j < 425
  · have b := block400 ⟨j-400,by omega⟩
    have eq : 400+(j-400)=j := by omega
    rwa [eq] at b
  by_cases h425 : j < 450
  · have b := block425 ⟨j-425,by omega⟩
    have eq : 425+(j-425)=j := by omega
    rwa [eq] at b
  by_cases h450 : j < 475
  · have b := block450 ⟨j-450,by omega⟩
    have eq : 450+(j-450)=j := by omega
    rwa [eq] at b
  have b := block475 ⟨j-475,by omega⟩
  have eq : 475+(j-475)=j := by omega
  rwa [eq] at b

private lemma same_digit {a b i : ℕ} (he : a ≡ b [MOD 10^(i+1)]) :
    a / 10^i % 10 = b / 10^i % 10 := by
  unfold Nat.ModEq at he
  rw [pow_succ] at he
  rw [← Nat.mod_mul_right_div_self a (10^i) 10,
      ← Nat.mod_mul_right_div_self b (10^i) 10, he]

/-- Every positive integer in the first of the three registered residue classes
has two consecutive equal decimal digits in one of its first fifteen powers. -/
theorem class1552895 (n : ℕ) (res : n % 2048000 = 1552895) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let z := n / 2048000
  let j := z % 500
  let v := 310579 + 409600 * j
  have hj : j < 500 := Nat.mod_lt _ (by decide)
  have nrep : n = 5 * (310579 + 409600*z) := by
    have q := Nat.mod_add_div n 2048000; dsimp [z]; omega
  have hmod : (310579 + 409600*z) ≡ v [MOD 204800000] := by
    dsimp [v,j]
    have h : z ≡ z % 500 [MOD 500] := by simp [Nat.ModEq]
    exact (h.mul_left' 409600).add_left 310579
  let k := (table[j]!).1
  let i := (table[j]!).2
  have good := allGood j hj
  change 1 ≤ k ∧ k ≤ 15 ∧ i + 1 ≤ k * 6 ∧ 10^(i+2) ∣ 5^k * 204800000 ∧
    (5*v)^k / 10^i % 10 = (5*v)^k / 10^(i+1) % 10 at good
  obtain ⟨hk,hmax,hi,divs,dt⟩ := good
  have c : n^k ≡ (5*v)^k [MOD 10^(i+2)] := by
    rw [nrep, mul_pow, mul_pow]
    exact ((hmod.pow k).mul_left' (5 ^ k)).of_dvd divs
  have c1 : n^k ≡ (5*v)^k [MOD 10^(i+1)] :=
    c.of_dvd (show 10^(i+1) ∣ 10^(i+2) by exact pow_dvd_pow _ (by omega))
  have d0 := same_digit c1
  have d1 := same_digit (i := i+1) c
  have nlarge : 10^6 ≤ n := by omega
  have bound : i+1 < (Nat.digits 10 (n^k)).length := by
    apply (Nat.lt_digits_length_iff (by decide) _).mpr
    calc
      10^(i+1) ≤ 10^(6*k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (10^6)^k := pow_mul _ _ _
      _ ≤ n^k := Nat.pow_le_pow_left nlarge _
  refine ⟨k,hk,hmax,i,bound,?_⟩
  rw [← List.getD_eq_getElem _ 0 (show i < _ by omega), ← List.getD_eq_getElem _ 0 bound,
    Nat.getD_digits _ _ (by decide), Nat.getD_digits _ _ (by decide)]
  exact d0.trans (dt.trans d1.symm)

end A217157Branch
#print axioms A217157Branch.class1552895
