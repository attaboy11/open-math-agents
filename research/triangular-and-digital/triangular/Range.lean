import OMAStatements.S_oeis_a239963

/-!
A finite, sharp-index version of Zhi-Wei Sun's conjecture, OEIS A239963.
The registry's order predicate is unchanged. Each odd number is certified
by a proper divisor or by a triangular primitive root. The latter uses
Mathlib's prime-divisor test for exact multiplicative order.
-/
namespace TriangularBound
open OMA.S_oeis_a239963

def Found (p limit : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ limit ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p

private def power (g d : ℕ) := (g ^ 100) ^ (d / 100) * g ^ (d % 100)

private theorem power_eq (g d : ℕ) : power g d = g ^ d := by
  unfold power
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private def test (p k limit : ℕ) : Bool :=
  let g := k*(k+1)/2
  decide (1 < k ∧ k < p) &&
   (decide (k ∣ p) ||
    (decide (k ≤ limit ∧ g < p ∧ power g (p-1) % p = 1) &&
     (p-1).primeFactorsList.all (fun q => decide (power g ((p-1)/q) % p ≠ 1))))

private theorem sound {p k limit : ℕ} (hp : Nat.Prime p) (ht : test p k limit = true) :
    Found p limit := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨⟨hk,hlt⟩,div|⟨⟨hlimit,hsmall,full⟩,short⟩⟩ := ht
  · rcases hp.eq_one_or_self_of_dvd k div with h|h <;> omega
  refine ⟨k,by omega,hlimit,hsmall,?_⟩
  have hpos := hp.one_lt
  unfold IsPrimitiveRootMod
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [power_eq] at full
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, full, Nat.cast_one]
  · intro q hq hd he
    have base := short q ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hq,hd⟩)
    rw [power_eq] at base
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p)] at he
    apply base
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    unfold Nat.ModEq at e
    rwa [Nat.mod_eq_of_lt hpos] at e

private def Window (a b : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p%2=1 → a ≤ p → p < b → Found p 18

private theorem merge {a b c : ℕ} (l : Window a b) (r : Window b c) : Window a c := by
  intro p hp ho hl hr
  by_cases h : p < b
  · exact l p hp ho hl h
  · exact r p hp ho (Nat.le_of_not_gt h) hr


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5 : Window 5 85 := by
  let ws : Array ℕ := #[2,2,3,3,3,3,2,2,3,4,5,3,2,2,3,5,5,3,3,2,3,4,7,3,2,5,3,3,3,3,5,7,3,6,5,3,7,2,3,3]
  have cert : ∀ i : Fin 40, test (5+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-5)/2,by omega⟩
  have eq : 5+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window85 : Window 85 167 := by
  let ws : Array ℕ := #[5,3,2,7,3,5,4,3,2,3,3,3,3,3,2,5,3,7,11,3,5,2,3,3,7,3,2,2,3,11,5,3,2,3,3,5,3,3,7,2,3]
  have cert : ∀ i : Fin 41, test (85+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-85)/2,by omega⟩
  have eq : 85+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window167 : Window 167 247 := by
  let ws : Array ℕ := #[4,13,3,2,5,3,3,4,3,5,11,3,6,4,3,2,2,3,7,5,3,11,2,3,5,7,3,13,2,3,3,3,3,2,5,3,6,10,3,5]
  have cert : ∀ i : Fin 40, test (167+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-167)/2,by omega⟩
  have eq : 167+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window247 : Window 247 329 := by
  let ws : Array ℕ := #[13,3,3,11,3,2,7,3,4,5,3,2,3,3,5,3,3,2,2,3,7,17,3,2,5,3,13,7,3,5,6,3,10,4,3,2,11,3,17,5,3]
  have cert : ∀ i : Fin 41, test (247+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-247)/2,by omega⟩
  have eq : 247+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window329 : Window 329 409 := by
  let ws : Array ℕ := #[7,2,3,5,4,3,11,7,3,3,10,3,2,5,3,6,19,3,5,3,3,7,3,3,13,2,3,4,5,3,2,17,3,5,3,3,2,13,3,11]
  have cert : ∀ i : Fin 40, test (329+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-329)/2,by omega⟩
  have eq : 329+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window409 : Window 409 491 := by
  let ws : Array ℕ := #[6,3,7,5,3,3,11,3,5,7,3,6,4,3,19,5,3,3,5,3,2,11,3,5,5,3,2,2,3,3,7,3,11,5,3,12,13,3,5,2,3]
  have cert : ∀ i : Fin 41, test (409+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-409)/2,by omega⟩
  have eq : 409+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window491 : Window 491 571 := by
  let ws : Array ℕ := #[3,17,3,7,4,3,4,5,3,2,7,3,5,11,3,2,6,3,17,23,3,13,5,3,7,4,3,5,9,3,19,7,3,2,13,3,3,5,3,2]
  have cert : ∀ i : Fin 40, test (491+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-491)/2,by omega⟩
  have eq : 491+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window571 : Window 571 653 := by
  let ws : Array ℕ := #[2,3,5,4,3,7,11,3,3,19,3,2,5,3,7,10,3,5,2,3,13,3,3,2,4,3,7,5,3,17,2,3,5,7,3,2,6,3,4,11,3]
  have cert : ∀ i : Fin 41, test (571+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-571)/2,by omega⟩
  have eq : 571+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window653 : Window 653 733 := by
  let ws : Array ℕ := #[2,5,3,3,3,3,5,23,3,11,9,3,2,7,3,3,5,3,13,2,3,5,17,3,2,19,3,7,3,3,23,5,3,10,7,3,5,4,3,17]
  have cert : ∀ i : Fin 40, test (653+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-653)/2,by omega⟩
  have eq : 653+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window733 : Window 733 815 := by
  let ws : Array ℕ := #[3,3,11,2,3,4,5,3,7,2,3,5,3,3,3,7,3,13,6,3,2,5,3,19,11,3,5,6,3,7,13,3,2,17,3,11,5,3,2,2,3]
  have cert : ∀ i : Fin 41, test (733+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-733)/2,by omega⟩
  have eq : 733+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window815 : Window 815 895 := by
  let ws : Array ℕ := #[5,19,3,2,2,3,3,3,3,7,5,3,10,29,3,5,7,3,23,3,3,2,2,3,4,5,3,11,13,3,5,9,3,2,7,3,4,7,3,19]
  have cert : ∀ i : Fin 40, test (815+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-815)/2,by omega⟩
  have eq : 815+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window895 : Window 895 977 := by
  let ws : Array ℕ := #[5,3,29,17,3,5,2,3,6,11,3,7,5,3,13,5,3,2,7,3,5,4,3,2,23,3,3,13,3,2,5,3,7,31,3,5,3,3,3,7,3]
  have cert : ∀ i : Fin 41, test (895+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-895)/2,by omega⟩
  have eq : 895+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window977 : Window 977 1057 := by
  let ws : Array ℕ := #[2,11,3,4,5,3,23,3,3,5,6,3,7,17,3,19,10,3,2,5,3,3,4,3,5,13,3,6,4,3,17,2,3,7,5,3,2,4,3,5]
  have cert : ∀ i : Fin 40, test (977+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-977)/2,by omega⟩
  have eq : 977+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1057 : Window 1057 1139 := by
  let ws : Array ℕ := #[7,3,2,2,3,11,3,3,29,5,3,13,23,3,5,2,3,3,5,3,2,7,3,4,5,3,2,11,3,5,3,3,19,2,3,7,10,3,11,5,3]
  have cert : ∀ i : Fin 41, test (1057+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-1057)/2,by omega⟩
  have eq : 1057+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1139 : Window 1139 1221 := by
  let ws : Array ℕ := #[17,7,3,5,31,3,18,4,3,13,19,3,3,5,3,7,4,3,5,11,3,4,7,3,3,29,3,2,5,3,11,12,3,5,17,3,7,3,3,2,23]
  have cert : ∀ i : Fin 41, test (1139+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-1139)/2,by omega⟩
  have eq : 1139+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1221 : Window 1221 1303 := by
  let ws : Array ℕ := #[3,4,5,3,2,2,3,5,3,3,17,11,3,29,6,3,7,5,3,3,13,3,5,7,3,31,19,3,2,2,3,3,5,3,3,2,3,5,4,3,2]
  have cert : ∀ i : Fin 41, test (1221+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-1221)/2,by omega⟩
  have eq : 1221+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1303 : Window 1303 1383 := by
  let ws : Array ℕ := #[3,3,3,7,3,13,5,3,12,6,3,5,2,3,11,31,3,7,13,3,17,5,3,19,7,3,5,23,3,2,29,3,4,37,3,2,5,3,7,3]
  have cert : ∀ i : Fin 40, test (1303+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-1303)/2,by omega⟩
  have eq : 1303+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1383 : Window 1383 1465 := by
  let ws : Array ℕ := #[3,5,19,3,13,7,3,11,5,3,23,5,3,2,17,3,5,13,3,7,2,3,3,3,3,2,5,3,6,11,3,5,2,3,3,9,3,31,2,3,7]
  have cert : ∀ i : Fin 41, test (1383+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-1383)/2,by omega⟩
  have eq : 1383+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1465 : Window 1465 1545 := by
  let ws : Array ℕ := #[5,3,13,3,3,5,7,3,2,2,3,4,6,3,2,5,3,3,19,3,5,11,3,11,17,3,37,7,3,3,5,3,11,4,3,5,29,3,23,3]
  have cert : ∀ i : Fin 40, test (1465+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-1465)/2,by omega⟩
  have eq : 1465+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1545 : Window 1545 1627 := by
  let ws : Array ℕ := #[3,7,3,3,2,5,3,16,7,3,5,2,3,4,11,3,19,2,3,4,5,3,7,37,3,5,13,3,2,7,3,4,6,3,2,5,3,3,3,3,5]
  have cert : ∀ i : Fin 41, test (1545+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-1545)/2,by omega⟩
  have eq : 1545+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1627 : Window 1627 1707 := by
  let ws : Array ℕ := #[2,3,7,23,3,2,11,3,31,5,3,17,13,3,5,5,3,11,2,3,3,3,3,7,5,3,23,41,3,5,7,3,19,7,3,2,2,3,13,5]
  have cert : ∀ i : Fin 40, test (1627+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-1627)/2,by omega⟩
  have eq : 1627+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1707 : Window 1707 1789 := by
  let ws : Array ℕ := #[3,2,29,3,5,17,3,2,2,3,11,7,3,2,5,3,37,4,3,5,2,3,17,5,3,7,3,3,41,5,3,29,7,3,5,4,3,13,4,3,5]
  have cert : ∀ i : Fin 41, test (1707+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-1707)/2,by omega⟩
  have eq : 1707+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1789 : Window 1789 1869 := by
  let ws : Array ℕ := #[3,3,11,5,3,7,11,3,5,13,3,3,7,3,23,17,3,4,5,3,31,2,3,5,11,3,7,19,3,4,43,3,17,5,3,11,3,3,5,6]
  have cert : ∀ i : Fin 40, test (1789+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-1789)/2,by omega⟩
  have eq : 1789+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1869 : Window 1869 1951 := by
  let ws : Array ℕ := #[3,7,4,3,6,3,3,7,5,3,2,31,3,5,7,3,2,11,3,3,23,3,2,5,3,19,17,3,5,41,3,15,5,3,13,7,3,29,5,3,2]
  have cert : ∀ i : Fin 41, test (1869+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-1869)/2,by omega⟩
  have eq : 1869+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1951 : Window 1951 2031 := by
  let ws : Array ℕ := #[2,3,5,19,3,37,13,3,7,11,3,2,5,3,3,7,3,5,2,3,11,6,3,2,2,3,5,5,3,7,2,3,5,4,3,43,7,3,3,3]
  have cert : ∀ i : Fin 40, test (1951+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-1951)/2,by omega⟩
  have eq : 1951+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2031 : Window 2031 2113 := by
  let ws : Array ℕ := #[3,19,5,3,6,13,3,5,23,3,7,3,3,11,29,3,4,5,3,2,19,3,5,31,3,2,2,3,5,7,3,7,5,3,3,11,3,5,7,3,6]
  have cert : ∀ i : Fin 41, test (2031+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-2031)/2,by omega⟩
  have eq : 2031+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2113 : Window 2113 2193 := by
  let ws : Array ℕ := #[4,3,29,13,3,11,5,3,2,5,3,5,4,3,2,2,3,19,7,3,2,5,3,17,7,3,5,11,3,13,41,3,7,4,3,37,5,3,11,7]
  have cert : ∀ i : Fin 40, test (2113+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-2113)/2,by omega⟩
  have eq : 2113+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2193 : Window 2193 2275 := by
  let ws : Array ℕ := #[3,5,13,3,31,6,3,4,47,3,2,5,3,7,3,3,5,17,3,23,7,3,2,2,3,3,5,3,13,4,3,5,37,3,7,31,3,3,3,3,2]
  have cert : ∀ i : Fin 41, test (2193+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-2193)/2,by omega⟩
  have eq : 2193+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2275 : Window 2275 2355 := by
  let ws : Array ℕ := #[5,3,43,14,3,5,6,3,29,3,3,3,11,3,7,5,3,2,2,3,5,7,3,11,23,3,13,17,3,2,5,3,4,4,3,5,2,3,13,13]
  have cert : ∀ i : Fin 40, test (2275+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-2275)/2,by omega⟩
  have eq : 2275+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2355 : Window 2355 2437 := by
  let ws : Array ℕ := #[3,2,7,3,17,5,3,23,2,3,5,10,3,2,4,3,7,3,3,2,5,3,10,7,3,5,29,3,3,19,3,2,41,3,4,5,3,7,11,3,5]
  have cert : ∀ i : Fin 41, test (2355+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-2355)/2,by omega⟩
  have eq : 2355+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2437 : Window 2437 2519 := by
  let ws : Array ℕ := #[3,3,3,7,3,4,31,3,11,5,3,3,23,3,5,2,3,7,4,3,2,37,3,13,5,3,19,47,3,5,11,3,41,2,3,23,13,3,7,5,3]
  have cert : ∀ i : Fin 41, test (2437+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-2437)/2,by omega⟩
  have eq : 2437+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2519 : Window 2519 2601 := by
  let ws : Array ℕ := #[11,18,3,5,7,3,3,17,3,43,2,3,4,5,3,2,3,3,5,3,3,13,11,3,17,7,3,31,5,3,3,29,3,5,13,3,6,4,3,7,23]
  have cert : ∀ i : Fin 41, test (2519+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-2519)/2,by omega⟩
  have eq : 2519+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2601 : Window 2601 2681 := by
  let ws : Array ℕ := #[3,19,5,3,2,7,3,5,4,3,4,43,3,37,11,3,2,5,3,7,19,3,5,2,3,11,7,3,2,2,3,4,5,3,17,5,3,5,5,3]
  have cert : ∀ i : Fin 40, test (2601+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-2601)/2,by omega⟩
  have eq : 2601+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2681 : Window 2681 2763 := by
  let ws : Array ℕ := #[7,2,3,4,12,3,2,5,3,3,37,3,5,2,3,7,4,3,11,2,3,7,5,3,2,2,3,5,7,3,2,13,3,41,3,3,2,5,3,31,11]
  have cert : ∀ i : Fin 41, test (2681+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-2681)/2,by omega⟩
  have eq : 2681+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2763 : Window 2763 2843 := by
  let ws : Array ℕ := #[3,5,2,3,17,47,3,2,7,3,11,5,3,2,3,3,5,3,3,2,6,3,7,53,3,29,5,3,3,7,3,5,11,3,19,4,3,2,17,3]
  have cert : ∀ i : Fin 40, test (2763+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-2763)/2,by omega⟩
  have eq : 2763+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2843 : Window 2843 2925 := by
  let ws : Array ℕ := #[3,5,3,7,4,3,5,9,3,2,7,3,47,19,3,13,5,3,6,43,3,5,3,3,7,11,3,2,13,3,4,5,3,2,41,3,5,3,3,23,37]
  have cert : ∀ i : Fin 41, test (2843+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-2843)/2,by omega⟩
  have eq : 2843+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window2925 : Window 2925 3005 := by
  let ws : Array ℕ := #[3,4,29,3,7,5,3,3,17,3,5,7,3,13,5,3,2,11,3,3,5,3,2,4,3,5,13,3,11,19,3,29,7,3,41,5,3,16,12,3]
  have cert : ∀ i : Fin 40, test (2925+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-2925)/2,by omega⟩
  have eq : 2925+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3005 : Window 3005 3087 := by
  let ws : Array ℕ := #[5,31,3,3,23,3,7,4,3,4,5,3,13,7,3,5,6,3,2,17,3,11,11,3,43,5,3,7,3,3,5,7,3,37,7,3,17,3,3,3,5]
  have cert : ∀ i : Fin 41, test (3005+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-3005)/2,by omega⟩
  have eq : 3005+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3087 : Window 3087 3167 := by
  let ws : Array ℕ := #[3,2,11,3,5,19,3,7,29,3,13,3,3,11,5,3,6,11,3,5,53,3,31,13,3,2,43,3,7,5,3,47,23,3,5,7,3,29,2,3]
  have cert : ∀ i : Fin 40, test (3087+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-3087)/2,by omega⟩
  have eq : 3087+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3167 : Window 3167 3249 := by
  let ws : Array ℕ := #[4,14,3,19,5,3,11,7,3,5,7,3,10,31,3,23,7,3,3,5,3,2,13,3,5,5,3,4,11,3,7,3,3,53,5,3,41,7,3,5,17]
  have cert : ∀ i : Fin 41, test (3167+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-3167)/2,by omega⟩
  have eq : 3167+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3249 : Window 3249 3329 := by
  let ws : Array ℕ := #[3,3,3,3,2,2,3,13,5,3,7,2,3,5,29,3,17,7,3,19,11,3,37,5,3,3,3,3,5,2,3,7,4,3,31,3,3,3,5,3]
  have cert : ∀ i : Fin 40, test (3249+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-3249)/2,by omega⟩
  have eq : 3249+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3329 : Window 3329 3411 := by
  let ws : Array ℕ := #[2,2,3,5,47,3,13,4,3,3,17,3,7,5,3,10,10,3,5,7,3,3,5,3,11,31,3,17,5,3,2,2,3,5,43,3,19,41,3,4,7]
  have cert : ∀ i : Fin 41, test (3329+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-3329)/2,by omega⟩
  have eq : 3329+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3411 : Window 3411 3491 := by
  let ws : Array ℕ := #[3,2,5,3,13,11,3,5,23,3,47,4,3,7,19,3,11,5,3,2,7,3,5,5,3,2,2,3,3,3,3,23,5,3,7,59,3,5,11,3]
  have cert : ∀ i : Fin 40, test (3411+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-3411)/2,by omega⟩
  have eq : 3411+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3491 : Window 3491 3573 := by
  let ws : Array ℕ := #[3,7,3,13,10,3,31,5,3,11,13,3,5,3,3,7,13,3,4,12,3,2,5,3,3,7,3,5,2,3,53,11,3,2,2,3,7,5,3,43,2]
  have cert : ∀ i : Fin 41, test (3491+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-3491)/2,by omega⟩
  have eq : 3491+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3573 : Window 3573 3653 := by
  let ws : Array ℕ := #[3,5,7,3,2,2,3,17,37,3,2,5,3,59,13,3,5,4,3,23,5,3,2,7,3,4,5,3,19,5,3,5,5,3,11,2,3,7,41,3]
  have cert : ∀ i : Fin 40, test (3573+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-3573)/2,by omega⟩
  have eq : 3573+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3653 : Window 3653 3735 := by
  let ws : Array ℕ := #[13,5,3,3,7,3,5,19,3,12,4,3,2,13,3,29,5,3,7,13,3,5,10,3,2,7,3,11,3,3,47,5,3,6,61,3,5,2,3,7,3]
  have cert : ∀ i : Fin 41, test (3653+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-3653)/2,by omega⟩
  have eq : 3653+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3735 : Window 3735 3817 := by
  let ws : Array ℕ := #[3,37,5,3,19,5,3,23,11,3,5,13,3,2,53,3,4,7,3,7,5,3,3,19,3,5,7,3,17,7,3,2,29,3,3,5,3,13,37,3,5]
  have cert : ∀ i : Fin 41, test (3735+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-3735)/2,by omega⟩
  have eq : 3735+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3817 : Window 3817 3899 := by
  let ws : Array ℕ := #[11,3,2,2,3,43,7,3,2,5,3,11,23,3,5,3,3,6,3,3,7,17,3,4,5,3,53,7,3,5,7,3,5,11,3,13,11,3,17,5,3]
  have cert : ∀ i : Fin 41, test (3817+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-3817)/2,by omega⟩
  have eq : 3817+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3899 : Window 3899 3979 := by
  let ws : Array ℕ := #[7,47,3,5,7,3,13,7,3,2,2,3,5,5,3,2,2,3,5,31,3,7,2,3,3,11,3,59,5,3,37,17,3,5,3,3,11,29,3,41]
  have cert : ∀ i : Fin 40, test (3899+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-3899)/2,by omega⟩
  have eq : 3899+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window3979 : Window 3979 4061 := by
  let ws : Array ℕ := #[23,3,7,5,3,2,13,3,5,7,3,2,2,3,4,19,3,2,5,3,3,6,3,5,2,3,29,37,3,11,7,3,13,5,3,2,4,3,5,4,3]
  have cert : ∀ i : Fin 41, test (3979+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-3979)/2,by omega⟩
  have eq : 3979+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4061 : Window 4061 4141 := by
  let ws : Array ℕ := #[31,17,3,7,13,3,2,5,3,10,7,3,5,61,3,3,3,3,17,4,3,11,5,3,7,7,3,5,23,3,13,7,3,4,6,3,2,5,3,3]
  have cert : ∀ i : Fin 40, test (4061+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-4061)/2,by omega⟩
  have eq : 4061+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4141 : Window 4141 4223 := by
  let ws : Array ℕ := #[41,3,5,11,3,7,4,3,2,2,3,23,5,3,11,43,3,5,4,3,37,47,3,53,59,3,7,5,3,13,10,3,5,7,3,3,11,3,2,2,3]
  have cert : ∀ i : Fin 41, test (4141+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-4141)/2,by omega⟩
  have eq : 4141+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4223 : Window 4223 4303 := by
  let ws : Array ℕ := #[41,5,3,2,2,3,5,19,3,2,2,3,31,7,3,2,5,3,3,4,3,5,17,3,7,7,3,7,11,3,3,5,3,2,7,3,5,5,3,11]
  have cert : ∀ i : Fin 40, test (4223+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-4223)/2,by omega⟩
  have eq : 4223+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4303 : Window 4303 4385 := by
  let ws : Array ℕ := #[13,3,59,31,3,19,5,3,7,29,3,5,2,3,61,7,3,2,4,3,43,5,3,2,19,3,5,5,3,7,2,3,11,17,3,2,5,3,29,13,3]
  have cert : ∀ i : Fin 41, test (4303+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-4303)/2,by omega⟩
  have eq : 4303+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4385 : Window 4385 4465 := by
  let ws : Array ℕ := #[5,41,3,6,23,3,2,53,3,7,5,3,2,11,3,5,7,3,2,2,3,19,43,3,11,5,3,23,6,3,5,2,3,3,61,3,2,7,3,4]
  have cert : ∀ i : Fin 40, test (4385+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-4385)/2,by omega⟩
  have eq : 4385+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4465 : Window 4465 4547 := by
  let ws : Array ℕ := #[5,3,41,17,3,5,11,3,2,9,3,7,67,3,2,5,3,11,7,3,5,2,3,13,6,3,2,2,3,3,5,3,7,23,3,5,13,3,19,7,3]
  have cert : ∀ i : Fin 41, test (4465+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-4465)/2,by omega⟩
  have eq : 4465+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4547 : Window 4547 4627 := by
  let ws : Array ℕ := #[3,3,3,29,5,3,47,10,3,5,2,3,7,17,3,23,19,3,4,5,3,13,5,3,5,3,3,43,2,3,17,11,3,7,5,3,31,3,3,5]
  have cert : ∀ i : Fin 40, test (4547+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-4547)/2,by omega⟩
  have eq : 4547+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4627 : Window 4627 4709 := by
  let ws : Array ℕ := #[7,3,11,41,3,2,2,3,3,5,3,2,2,3,5,5,3,59,2,3,13,7,3,2,5,3,10,31,3,5,43,3,3,13,3,7,37,3,4,5,3]
  have cert : ∀ i : Fin 41, test (4627+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-4627)/2,by omega⟩
  have eq : 4627+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4709 : Window 4709 4789 := by
  let ws : Array ℕ := #[17,7,3,5,53,3,3,2,3,29,10,3,6,5,3,7,11,3,5,47,3,12,7,3,67,2,3,11,5,3,19,13,3,5,17,3,7,3,3,3]
  have cert : ∀ i : Fin 40, test (4709+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-4709)/2,by omega⟩
  have eq : 4709+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4789 : Window 4789 4871 := by
  let ws : Array ℕ := #[3,3,2,5,3,6,6,3,5,11,3,17,3,3,2,61,3,7,5,3,11,2,3,5,7,3,47,29,3,37,13,3,23,5,3,43,6,3,5,31,3]
  have cert : ∀ i : Fin 41, test (4789+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-4789)/2,by omega⟩
  have eq : 4789+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4871 : Window 4871 4951 := by
  let ws : Array ℕ := #[10,11,3,2,7,3,19,5,3,2,67,3,5,59,3,13,2,3,7,3,3,17,5,3,12,7,3,5,13,3,3,3,3,2,11,3,4,5,3,7]
  have cert : ∀ i : Fin 40, test (4871+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-4871)/2,by omega⟩
  have eq : 4871+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window4951 : Window 4951 5033 := by
  let ws : Array ℕ := #[3,3,5,3,3,11,7,3,4,7,3,2,5,3,13,17,3,5,2,3,7,5,3,19,2,3,3,5,3,2,5,3,5,29,3,2,2,3,11,47,3]
  have cert : ∀ i : Fin 41, test (4951+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-4951)/2,by omega⟩
  have eq : 4951+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5033 : Window 5033 5115 := by
  let ws : Array ℕ := #[7,5,3,10,71,3,5,7,3,3,31,3,13,4,3,61,5,3,37,11,3,5,3,3,2,13,3,4,7,3,11,5,3,3,3,3,5,7,3,19,10]
  have cert : ∀ i : Fin 41, test (5033+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-5033)/2,by omega⟩
  have eq : 5033+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5115 : Window 5115 5197 := by
  let ws : Array ℕ := #[3,7,2,3,47,5,3,23,7,3,5,11,3,53,37,3,3,19,3,3,5,3,7,13,3,5,3,3,3,7,3,31,4,3,71,5,3,2,29,3,5]
  have cert : ∀ i : Fin 41, test (5115+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-5115)/2,by omega⟩
  have eq : 5115+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5197 : Window 5197 5277 := by
  let ws : Array ℕ := #[6,3,7,11,3,41,11,3,13,5,3,17,23,3,5,16,3,6,4,3,2,13,3,7,5,3,29,59,3,5,7,3,2,19,3,23,11,3,2,5]
  have cert : ∀ i : Fin 40, test (5197+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-5197)/2,by omega⟩
  have eq : 5197+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5277 : Window 5277 5359 := by
  let ws : Array ℕ := #[3,6,7,3,5,17,3,11,67,3,2,7,3,4,5,3,2,47,3,5,13,3,17,9,3,7,73,3,2,5,3,19,7,3,5,2,3,10,53,3,11]
  have cert : ∀ i : Fin 41, test (5277+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-5277)/2,by omega⟩
  have eq : 5277+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5359 : Window 5359 5439 := by
  let ws : Array ℕ := #[23,3,31,5,3,7,41,3,5,19,3,2,7,3,3,17,3,2,5,3,6,11,3,5,2,3,7,3,3,2,2,3,11,5,3,61,2,3,5,3]
  have cert : ∀ i : Fin 40, test (5359+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-5359)/2,by omega⟩
  have eq : 5359+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5439 : Window 5439 5521 := by
  let ws : Array ℕ := #[3,2,2,3,13,7,3,7,5,3,53,43,3,5,7,3,6,13,3,2,2,3,3,5,3,11,17,3,5,23,3,4,2,3,3,7,3,37,5,3,12]
  have cert : ∀ i : Fin 41, test (5439+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-5439)/2,by omega⟩
  have eq : 5439+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5521 : Window 5521 5601 := by
  let ws : Array ℕ := #[7,3,5,3,3,4,11,3,7,29,3,23,5,3,31,7,3,5,3,3,67,2,3,19,12,3,2,5,3,7,3,3,5,37,3,18,7,3,29,11]
  have cert : ∀ i : Fin 40, test (5521+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-5521)/2,by omega⟩
  have eq : 5521+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5601 : Window 5601 5683 := by
  let ws : Array ℕ := #[3,13,5,3,71,31,3,5,41,3,7,3,3,17,13,3,43,5,3,6,7,3,5,2,3,3,3,3,2,4,3,7,5,3,2,53,3,5,7,3,13]
  have cert : ∀ i : Fin 41, test (5601+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-5601)/2,by omega⟩
  have eq : 5601+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5683 : Window 5683 5763 := by
  let ws : Array ℕ := #[2,3,11,6,3,2,5,3,41,3,3,5,13,3,18,29,3,2,7,3,59,5,3,17,11,3,5,4,3,2,4,3,7,4,3,11,5,3,13,7]
  have cert : ∀ i : Fin 40, test (5683+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-5683)/2,by omega⟩
  have eq : 5683+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5763 : Window 5763 5845 := by
  let ws : Array ℕ := #[3,5,73,3,29,23,3,53,2,3,4,5,3,7,3,3,5,11,3,2,7,3,4,37,3,2,5,3,11,3,3,5,2,3,7,19,3,13,3,3,3]
  have cert : ∀ i : Fin 41, test (5763+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-5763)/2,by omega⟩
  have eq : 5763+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5845 : Window 5845 5925 := by
  let ws : Array ℕ := #[5,3,2,5,3,5,4,3,2,11,3,3,4,3,7,5,3,10,18,3,5,7,3,43,71,3,2,17,3,4,5,3,19,23,3,5,61,3,31,2]
  have cert : ∀ i : Fin 40, test (5845+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-5845)/2,by omega⟩
  have eq : 5845+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window5925 : Window 5925 6007 := by
  let ws : Array ℕ := #[3,4,7,3,17,5,3,3,13,3,5,19,3,11,5,3,7,59,3,67,5,3,47,7,3,5,43,3,2,31,3,3,53,3,13,5,3,7,17,3,5]
  have cert : ∀ i : Fin 41, test (5925+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-5925)/2,by omega⟩
  have eq : 5925+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6007 : Window 6007 6087 := by
  let ws : Array ℕ := #[2,3,3,7,3,11,13,3,19,5,3,2,37,3,5,3,3,7,7,3,4,23,3,2,5,3,73,11,3,5,6,3,13,4,3,59,6,3,7,5]
  have cert : ∀ i : Fin 40, test (6007+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-6007)/2,by omega⟩
  have eq : 6007+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6087 : Window 6087 6169 := by
  let ws : Array ℕ := #[3,2,12,3,5,7,3,5,17,3,31,41,3,2,5,3,29,6,3,5,11,3,3,3,3,17,7,3,4,5,3,11,2,3,5,47,3,61,2,3,7]
  have cert : ∀ i : Fin 41, test (6087+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-6087)/2,by omega⟩
  have eq : 6087+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6169 : Window 6169 6249 := by
  let ws : Array ℕ := #[31,3,2,5,3,37,7,3,5,23,3,41,11,3,2,2,3,5,5,3,7,4,3,5,4,3,2,7,3,13,3,3,23,5,3,17,79,3,5,3]
  have cert : ∀ i : Fin 40, test (6169+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-6169)/2,by omega⟩
  have eq : 6169+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6249 : Window 6249 6331 := by
  let ws : Array ℕ := #[3,7,13,3,2,11,3,4,5,3,2,10,3,5,3,3,11,61,3,4,19,3,7,5,3,3,4,3,5,7,3,6,59,3,2,71,3,3,5,3,2]
  have cert : ∀ i : Fin 41, test (6249+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-6249)/2,by omega⟩
  have eq : 6249+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6331 : Window 6331 6413 := by
  let ws : Array ℕ := #[13,3,5,4,3,17,2,3,11,7,3,2,5,3,10,6,3,5,2,3,23,3,3,7,2,3,13,5,3,2,7,3,5,5,3,37,19,3,43,13,3]
  have cert : ∀ i : Fin 41, test (6331+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-6331)/2,by omega⟩
  have eq : 6331+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6413 : Window 6413 6495 := by
  let ws : Array ℕ := #[11,5,3,7,3,3,5,2,3,59,7,3,41,47,3,17,5,3,2,2,3,5,11,3,7,23,3,29,11,3,2,5,3,11,6,3,5,13,3,3,43]
  have cert : ∀ i : Fin 41, test (6413+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-6413)/2,by omega⟩
  have eq : 6413+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6495 : Window 6495 6575 := by
  let ws : Array ℕ := #[3,73,67,3,7,5,3,23,17,3,5,7,3,3,11,3,61,10,3,47,5,3,13,31,3,5,2,3,16,4,3,79,7,3,5,5,3,2,2,3]
  have cert : ∀ i : Fin 40, test (6495+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-6495)/2,by omega⟩
  have eq : 6495+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6575 : Window 6575 6657 := by
  let ws : Array ℕ := #[5,5,3,6,29,3,7,11,3,19,5,3,12,7,3,5,2,3,11,17,3,13,2,3,37,5,3,7,19,3,5,3,3,29,7,3,17,61,3,2,5]
  have cert : ∀ i : Fin 41, test (6575+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-6575)/2,by omega⟩
  have eq : 6575+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6657 : Window 6657 6737 := by
  let ws : Array ℕ := #[3,3,3,3,5,59,3,7,4,3,11,5,3,41,5,3,2,2,3,5,37,3,4,3,3,19,3,3,7,5,3,10,11,3,5,7,3,53,5,3]
  have cert : ∀ i : Fin 40, test (6657+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-6657)/2,by omega⟩
  have eq : 6657+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6737 : Window 6737 6819 := by
  let ws : Array ℕ := #[2,23,3,11,5,3,17,43,3,5,29,3,2,2,3,67,7,3,13,5,3,3,6,3,5,11,3,6,4,3,7,13,3,3,5,3,11,7,3,5,17]
  have cert : ∀ i : Fin 41, test (6737+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-6737)/2,by omega⟩
  have eq : 6737+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6819 : Window 6819 6899 := by
  let ws : Array ℕ := #[3,19,2,3,3,3,3,2,5,3,7,10,3,5,41,3,13,7,3,2,19,3,4,5,3,2,2,3,5,13,3,7,7,3,71,83,3,61,5,3]
  have cert : ∀ i : Fin 40, test (6819+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-6819)/2,by omega⟩
  have eq : 6819+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6899 : Window 6899 6981 := by
  let ws : Array ℕ := #[3,67,3,5,2,3,6,31,3,2,11,3,7,5,3,13,29,3,5,7,3,11,53,3,3,4,3,17,5,3,7,6,3,5,4,3,3,19,3,2,7]
  have cert : ∀ i : Fin 41, test (6899+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-6899)/2,by omega⟩
  have eq : 6899+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window6981 : Window 6981 7061 := by
  let ws : Array ℕ := #[3,4,5,3,29,3,3,5,5,3,2,47,3,7,43,3,2,5,3,3,7,3,5,9,3,79,13,3,31,2,3,3,5,3,7,11,3,5,4,3]
  have cert : ∀ i : Fin 40, test (6981+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-6981)/2,by omega⟩
  have eq : 6981+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7061 : Window 7061 7143 := by
  let ws : Array ℕ := #[23,7,3,37,3,3,11,5,3,6,73,3,5,19,3,7,41,3,47,31,3,4,5,3,2,13,3,5,11,3,2,17,3,5,14,3,7,5,3,11,37]
  have cert : ∀ i : Fin 41, test (7061+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-7061)/2,by omega⟩
  have eq : 7061+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7143 : Window 7143 7223 := by
  let ws : Array ℕ := #[3,5,7,3,6,23,3,17,2,3,13,5,3,67,71,3,5,4,3,43,11,3,3,7,3,2,5,3,23,19,3,5,2,3,7,5,3,7,4,3]
  have cert : ∀ i : Fin 40, test (7143+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-7143)/2,by omega⟩
  have eq : 7143+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7223 : Window 7223 7305 := by
  let ws : Array ℕ := #[31,5,3,2,7,3,5,5,3,13,2,3,4,11,3,2,5,3,7,53,3,5,13,3,11,7,3,19,29,3,3,5,3,37,23,3,5,6,3,7,67]
  have cert : ∀ i : Fin 41, test (7223+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-7223)/2,by omega⟩
  have eq : 7223+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7305 : Window 7305 7385 := by
  let ws : Array ℕ := #[3,3,3,3,71,5,3,13,10,3,5,17,3,3,3,3,11,41,3,7,5,3,2,3,3,5,7,3,17,37,3,53,6,3,73,5,3,47,11,3]
  have cert : ∀ i : Fin 40, test (7305+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-7305)/2,by omega⟩
  have eq : 7305+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7385 : Window 7385 7467 := by
  let ws : Array ℕ := #[5,83,3,19,4,3,13,7,3,11,5,3,31,2,3,5,9,3,41,13,3,7,17,3,2,5,3,43,7,3,5,11,3,3,29,3,2,2,3,17,5]
  have cert : ∀ i : Fin 41, test (7385+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-7385)/2,by omega⟩
  have eq : 7385+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7467 : Window 7467 7547 := by
  let ws : Array ℕ := #[3,7,31,3,5,3,3,3,7,3,4,7,3,59,5,3,3,13,3,5,6,3,7,11,3,2,73,3,3,5,3,2,17,3,5,5,3,2,19,3]
  have cert : ∀ i : Fin 40, test (7467+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-7467)/2,by omega⟩
  have eq : 7467+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7547 : Window 7547 7629 := by
  let ws : Array ℕ := #[3,3,3,7,5,3,12,13,3,5,7,3,67,3,3,2,11,3,4,5,3,5,3,3,5,71,3,11,2,3,4,7,3,23,5,3,19,3,3,5,29]
  have cert : ∀ i : Fin 41, test (7547+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-7547)/2,by omega⟩
  have eq : 7547+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7629 : Window 7629 7711 := by
  let ws : Array ℕ := #[3,13,17,3,7,5,3,3,5,3,2,7,3,5,13,3,47,79,3,11,3,3,2,5,3,7,16,3,5,3,3,4,7,3,43,2,3,4,5,3,13]
  have cert : ∀ i : Fin 41, test (7629+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-7629)/2,by omega⟩
  have eq : 7629+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7711 : Window 7711 7793 := by
  let ws : Array ℕ := #[11,3,5,3,3,7,2,3,4,59,3,11,5,3,71,7,3,5,61,3,23,4,3,6,2,3,7,5,3,17,19,3,5,7,3,31,43,3,13,6,3]
  have cert : ∀ i : Fin 41, test (7711+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-7711)/2,by omega⟩
  have eq : 7711+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7793 : Window 7793 7873 := by
  let ws : Array ℕ := #[2,5,3,11,29,3,5,37,3,73,13,3,2,7,3,4,5,3,2,41,3,5,17,3,5,11,3,7,47,3,7,5,3,29,7,3,5,2,3,17]
  have cert : ∀ i : Fin 40, test (7793+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-7793)/2,by omega⟩
  have eq : 7793+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7873 : Window 7873 7955 := by
  let ws : Array ℕ := #[4,3,2,2,3,5,5,3,7,13,3,5,53,3,2,7,3,3,11,3,41,5,3,6,89,3,5,2,3,7,3,3,2,17,3,13,5,3,2,3,3]
  have cert : ∀ i : Fin 41, test (7873+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-7873)/2,by omega⟩
  have eq : 7873+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window7955 : Window 7955 8035 := by
  let ws : Array ℕ := #[5,73,3,19,7,3,31,13,3,7,5,3,79,23,3,5,7,3,61,7,3,11,19,3,53,5,3,2,14,3,5,4,3,13,71,3,23,7,3,29]
  have cert : ∀ i : Fin 40, test (7955+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-7955)/2,by omega⟩
  have eq : 7955+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8035 : Window 8035 8117 := by
  let ws : Array ℕ := #[5,3,10,11,3,5,13,3,83,5,3,7,2,3,11,5,3,2,7,3,5,41,3,2,59,3,4,16,3,2,5,3,7,3,3,5,11,3,10,7,3]
  have cert : ∀ i : Fin 41, test (8035+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-8035)/2,by omega⟩
  have eq : 8035+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8117 : Window 8117 8197 := by
  let ws : Array ℕ := #[2,23,3,3,5,3,11,47,3,5,79,3,7,17,3,3,29,3,31,5,3,41,10,3,5,2,3,4,11,3,13,2,3,7,5,3,19,11,3,5]
  have cert : ∀ i : Fin 40, test (8117+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-8117)/2,by omega⟩
  have eq : 8117+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8197 : Window 8197 8279 := by
  let ws : Array ℕ := #[7,3,59,13,3,29,6,3,43,5,3,3,7,3,5,19,3,10,4,3,2,7,3,3,5,3,73,37,3,5,23,3,11,2,3,7,4,3,2,5,3]
  have cert : ∀ i : Fin 41, test (8197+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-8197)/2,by omega⟩
  have eq : 8197+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8279 : Window 8279 8359 := by
  let ws : Array ℕ := #[17,7,3,5,2,3,3,3,3,2,43,3,19,5,3,7,2,3,5,3,3,53,7,3,11,11,3,13,5,3,31,19,3,5,17,3,7,4,3,61]
  have cert : ∀ i : Fin 40, test (8279+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-8279)/2,by omega⟩
  have eq : 8279+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8359 : Window 8359 8441 := by
  let ws : Array ℕ := #[13,3,5,5,3,2,11,3,5,4,3,17,83,3,3,3,3,7,5,3,37,31,3,5,7,3,13,47,3,19,2,3,4,5,3,2,2,3,5,11,3]
  have cert : ∀ i : Fin 41, test (8359+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-8359)/2,by omega⟩
  have eq : 8359+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8441 : Window 8441 8521 := by
  let ws : Array ℕ := #[23,2,3,4,7,3,79,5,3,11,3,3,5,2,3,43,37,3,7,61,3,17,5,3,13,7,3,5,29,3,4,11,3,47,67,3,3,5,3,7]
  have cert : ∀ i : Fin 40, test (8441+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-8441)/2,by omega⟩
  have eq : 8441+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8521 : Window 8521 8603 := by
  let ws : Array ℕ := #[10,3,5,3,3,19,7,3,2,2,3,4,5,3,83,17,3,5,43,3,7,2,3,13,11,3,2,5,3,23,3,3,5,31,3,11,13,3,2,2,3]
  have cert : ∀ i : Fin 41, test (8521+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-8521)/2,by omega⟩
  have eq : 8521+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8603 : Window 8603 8683 := by
  let ws : Array ℕ := #[7,5,3,2,79,3,5,7,3,37,2,3,3,3,3,89,5,3,53,6,3,5,2,3,41,17,3,11,7,3,4,5,3,2,13,3,5,3,3,5]
  have cert : ∀ i : Fin 40, test (8603+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-8603)/2,by omega⟩
  have eq : 8603+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8683 : Window 8683 8765 := by
  let ws : Array ℕ := #[19,3,7,11,3,2,5,3,3,7,3,5,6,3,31,4,3,23,2,3,11,5,3,7,2,3,5,5,3,2,7,3,3,13,3,2,5,3,19,17,3]
  have cert : ∀ i : Fin 41, test (8683+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-8683)/2,by omega⟩
  have eq : 8683+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8765 : Window 8765 8845 := by
  let ws : Array ℕ := #[5,11,3,7,31,3,67,7,3,4,5,3,11,59,3,5,19,3,13,9,3,4,23,3,7,5,3,3,4,3,5,7,3,6,11,3,2,2,3,37]
  have cert : ∀ i : Fin 40, test (8765+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-8765)/2,by omega⟩
  have eq : 8765+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8845 : Window 8845 8927 := by
  let ws : Array ℕ := #[5,3,2,53,3,5,17,3,2,2,3,5,7,3,19,5,3,13,83,3,5,2,3,17,5,3,7,11,3,29,5,3,59,7,3,5,37,3,11,2,3]
  have cert : ∀ i : Fin 41, test (8845+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-8845)/2,by omega⟩
  have eq : 8845+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window8927 : Window 8927 9009 := by
  let ws : Array ℕ := #[79,10,3,10,5,3,7,3,3,5,23,3,13,7,3,13,17,3,3,5,3,2,2,3,5,47,3,7,13,3,11,89,3,17,5,3,6,6,3,5,2]
  have cert : ∀ i : Fin 41, test (8927+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-8927)/2,by omega⟩
  have eq : 8927+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9009 : Window 9009 9091 := by
  let ws : Array ℕ := #[3,4,3,3,71,29,3,7,5,3,2,11,3,5,7,3,2,2,3,83,6,3,11,5,3,3,13,3,5,2,3,47,43,3,29,7,3,31,5,3,61]
  have cert : ∀ i : Fin 41, test (9009+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-9009)/2,by omega⟩
  have eq : 9009+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9091 : Window 9091 9171 := by
  let ws : Array ℕ := #[2,3,5,11,3,19,3,3,7,4,3,13,5,3,11,7,3,5,2,3,23,3,3,2,13,3,41,5,3,7,2,3,5,3,3,2,7,3,89,53]
  have cert : ∀ i : Fin 40, test (9091+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-9091)/2,by omega⟩
  have eq : 9091+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9171 : Window 9171 9253 := by
  let ws : Array ℕ := #[3,2,5,3,67,3,3,5,2,3,7,29,3,17,2,3,3,5,3,2,61,3,5,13,3,4,23,3,3,11,3,7,5,3,18,12,3,5,7,3,11]
  have cert : ∀ i : Fin 41, test (9171+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-9171)/2,by omega⟩
  have eq : 9171+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9253 : Window 9253 9333 := by
  let ws : Array ℕ := #[19,3,2,47,3,59,5,3,13,73,3,5,5,3,2,2,3,37,7,3,2,5,3,17,71,3,5,41,3,6,67,3,7,2,3,3,5,3,19,7]
  have cert : ∀ i : Fin 40, test (9253+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-9253)/2,by omega⟩
  have eq : 9253+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9333 : Window 9333 9415 := by
  let ws : Array ℕ := #[3,5,6,3,4,3,3,13,3,3,47,5,3,7,11,3,5,17,3,3,7,3,2,83,3,11,5,3,41,2,3,5,5,3,7,2,3,23,97,3,2]
  have cert : ∀ i : Fin 41, test (9333+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-9333)/2,by omega⟩
  have eq : 9333+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9415 : Window 9415 9495 := by
  let ws : Array ℕ := #[5,3,6,3,3,5,11,3,6,5,3,6,10,3,7,5,3,11,13,3,5,7,3,2,2,3,3,17,3,2,5,3,12,19,3,5,53,3,3,11]
  have cert : ∀ i : Fin 40, test (9415+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-9415)/2,by omega⟩
  have eq : 9415+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9495 : Window 9495 9577 := by
  let ws : Array ℕ := #[3,2,7,3,13,5,3,37,2,3,5,31,3,2,89,3,7,13,3,2,5,3,3,7,3,5,2,3,10,41,3,19,11,3,73,5,3,7,17,3,5]
  have cert : ∀ i : Fin 41, test (9495+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-9495)/2,by omega⟩
  have eq : 9495+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9577 : Window 9577 9659 := by
  let ws : Array ℕ := #[61,3,11,7,3,3,43,3,53,5,3,29,12,3,5,13,3,7,3,3,59,5,3,4,5,3,2,2,3,5,23,3,31,2,3,11,6,3,7,5,3]
  have cert : ∀ i : Fin 41, test (9577+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-9577)/2,by omega⟩
  have eq : 9577+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9659 : Window 9659 9741 := by
  let ws : Array ℕ := #[13,3,3,5,7,3,19,17,3,2,2,3,23,5,3,2,11,3,5,4,3,89,31,3,17,7,3,11,5,3,12,6,3,5,71,3,37,9,3,7,2]
  have cert : ∀ i : Fin 41, test (9659+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-9659)/2,by omega⟩
  have eq : 9659+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9741 : Window 9741 9821 := by
  let ws : Array ℕ := #[3,4,5,3,2,7,3,5,11,3,43,13,3,4,13,3,29,5,3,7,3,3,5,2,3,11,7,3,97,41,3,3,5,3,17,2,3,5,4,3]
  have cert : ∀ i : Fin 40, test (9741+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-9741)/2,by omega⟩
  have eq : 9741+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9821 : Window 9821 9903 := by
  let ws : Array ℕ := #[7,11,3,31,4,3,2,5,3,6,13,3,5,43,3,3,59,3,3,5,3,7,5,3,71,2,3,5,7,3,41,2,3,4,11,3,13,5,3,19,3]
  have cert : ∀ i : Fin 41, test (9821+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-9821)/2,by omega⟩
  have eq : 9821+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9903 : Window 9903 9983 := by
  let ws : Array ℕ := #[3,5,2,3,11,23,3,47,7,3,3,5,3,2,4,3,5,19,3,5,61,3,7,3,3,37,5,3,23,7,3,5,2,3,13,17,3,11,17,3]
  have cert : ∀ i : Fin 40, test (9903+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-9903)/2,by omega⟩
  have eq : 9903+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window9983 : Window 9983 10065 := by
  let ws : Array ℕ := #[67,5,3,7,97,3,5,13,3,73,7,3,4,6,3,17,5,3,43,11,3,5,37,3,7,79,3,7,2,3,11,5,3,13,19,3,5,89,3,2,29]
  have cert : ∀ i : Fin 41, test (9983+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-9983)/2,by omega⟩
  have eq : 9983+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window10065 : Window 10065 10145 := by
  let ws : Array ℕ := #[3,3,4,3,7,5,3,10,17,3,5,7,3,3,5,3,23,2,3,4,5,3,11,11,3,5,67,3,29,53,3,13,7,3,2,5,3,3,3,3]
  have cert : ∀ i : Fin 40, test (10065+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 40 := ⟨(p-10065)/2,by omega⟩
  have eq : 10065+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window10145 : Window 10145 10227 := by
  let ws : Array ℕ := #[5,73,3,6,11,3,7,2,3,3,5,3,2,7,3,5,4,3,2,17,3,61,23,3,2,5,3,7,101,3,5,59,3,3,7,3,17,11,3,4,5]
  have cert : ∀ i : Fin 41, test (10145+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-10145)/2,by omega⟩
  have eq : 10145+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window10227 : Window 10227 10309 := by
  let ws : Array ℕ := #[3,53,13,3,5,29,3,7,7,3,4,37,3,2,5,3,4,31,3,5,6,3,6,4,3,43,19,3,7,5,3,2,41,3,5,7,3,2,2,3,11]
  have cert : ∀ i : Fin 41, test (10227+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-10227)/2,by omega⟩
  have eq : 10227+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window10309 : Window 10309 10391 := by
  let ws : Array ℕ := #[13,3,2,5,3,17,6,3,5,23,3,3,5,3,2,7,3,4,5,3,79,11,3,5,3,3,13,43,3,7,10,3,11,5,3,97,7,3,5,13,3]
  have cert : ∀ i : Fin 41, test (10309+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin 41 := ⟨(p-10309)/2,by omega⟩
  have eq : 10309+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h

theorem upper (p : ℕ) (hp : Nat.Prime p) (lo : 3 < p) (hi : p < 10391) :
    Found p 18 := by
  have cert : Window 5 10391 :=
    (merge (merge (merge (merge (merge (merge (merge window5 window85) (merge window167 window247)) (merge (merge window329 window409) (merge window491 window571))) (merge (merge (merge window653 window733) (merge window815 window895)) (merge (merge window977 window1057) (merge window1139 window1221)))) (merge (merge (merge (merge window1303 window1383) (merge window1465 window1545)) (merge (merge window1627 window1707) (merge window1789 window1869))) (merge (merge (merge window1951 window2031) (merge window2113 window2193)) (merge (merge window2275 window2355) (merge window2437 window2519))))) (merge (merge (merge (merge (merge window2601 window2681) (merge window2763 window2843)) (merge (merge window2925 window3005) (merge window3087 window3167))) (merge (merge (merge window3249 window3329) (merge window3411 window3491)) (merge (merge window3573 window3653) (merge window3735 window3817)))) (merge (merge (merge (merge window3899 window3979) (merge window4061 window4141)) (merge (merge window4223 window4303) (merge window4385 window4465))) (merge (merge (merge window4547 window4627) (merge window4709 window4789)) (merge (merge window4871 window4951) (merge window5033 window5115)))))) (merge (merge (merge (merge (merge (merge window5197 window5277) (merge window5359 window5439)) (merge (merge window5521 window5601) (merge window5683 window5763))) (merge (merge (merge window5845 window5925) (merge window6007 window6087)) (merge (merge window6169 window6249) (merge window6331 window6413)))) (merge (merge (merge (merge window6495 window6575) (merge window6657 window6737)) (merge (merge window6819 window6899) (merge window6981 window7061))) (merge (merge (merge window7143 window7223) (merge window7305 window7385)) (merge (merge window7467 window7547) (merge window7629 window7711))))) (merge (merge (merge (merge (merge window7793 window7873) (merge window7955 window8035)) (merge (merge window8117 window8197) (merge window8279 window8359))) (merge (merge (merge window8441 window8521) (merge window8603 window8683)) (merge (merge window8765 window8845) (merge window8927 window9009)))) (merge (merge (merge (merge window9091 window9171) (merge window9253 window9333)) (merge (merge window9415 window9495) (merge window9577 window9659))) (merge (merge (merge window9741 window9821) (merge window9903 window9983)) (merge (merge window10065 window10145) (merge window10227 window10309)))))))
  have ho : p%2=1 := by
    by_contra h
    have d : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rcases hp.eq_one_or_self_of_dvd _ d with e|e <;> omega
  exact cert p hp ho (by omega) hi

theorem lastPrime : Found 10391 19 :=
  sound (k := 19) (by norm_num) (by decide +kernel)

-- The exact statement registered as H1 of #162991.
theorem registered :
  ∀ p : ℕ, Nat.Prime p → 3 < p → p ≤ 3000 →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p := by
  intro p hp lo hi
  obtain ⟨k, hk, _, hlt, hprim⟩ := upper p hp lo (by omega)
  exact ⟨k, hk, hlt, hprim⟩

end TriangularBound
