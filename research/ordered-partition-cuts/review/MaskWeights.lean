import Check21
import NumericMask

/-! Correctness of the least-significant-bit first composition-weight decoder. -/
namespace ReviewedMask
open CutIncidence Finset

/-- Scan the next k possible cuts, beginning with a positive partially filled block. -/
def runList : ℕ → ℕ → ℕ → List ℕ
  | 0, _, len => [len]
  | k+1, m, len =>
    if m%2=0 then runList k (m/2) (len+1) else len :: runList k (m/2) 1

theorem fact_eq (n : ℕ) : Check21.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Check21.fact, Nat.factorial_succ, ih]

theorem partProd_runs (k m len : ℕ) :
    Check21.partProd k m len = ((runList k m len).map Nat.factorial).prod := by
  induction k generalizing m len with
  | zero => simp [Check21.partProd,runList,fact_eq]
  | succ k ih =>
    by_cases h : m%2=0 <;> simp [Check21.partProd,runList,h,ih,fact_eq]

theorem sum_runs (k m len : ℕ) : (runList k m len).sum=len+k := by
  induction k generalizing m len with
  | zero => simp [runList]
  | succ k ih => by_cases h : m%2=0 <;> simp [runList,h,ih] <;> omega

theorem positive_runs (k m len : ℕ) (h : 0<len) : ∀ a∈runList k m len, 0<a := by
  induction k generalizing m len with
  | zero => simpa [runList] using h
  | succ k ih =>
    by_cases hz : m%2=0
    · simpa [runList,hz] using ih (m/2) (len+1) (by omega)
    · simpa [runList,hz,h] using ih (m/2) 1 (by omega)

private theorem split_bits (k m x d : ℕ) :
    (∃ i<k+1, m.testBit i=true ∧ x=d+i) ↔
    (m.testBit 0=true ∧ x=d) ∨ ∃ i<k, (m/2).testBit i=true ∧ x=d+1+i := by
  constructor
  · rintro ⟨i,hi,hb,hx⟩
    cases i with
    | zero => exact Or.inl ⟨hb,by omega⟩
    | succ i => exact Or.inr ⟨i,by omega,Nat.testBit_succ m i ▸ hb,by omega⟩
  · rintro (⟨hb,hx⟩|⟨i,hi,hb,hx⟩)
    · exact ⟨0,by omega,hb,by omega⟩
    · exact ⟨i+1,by omega,by rwa [Nat.testBit_succ],by omega⟩

theorem mem_run_boundaries (k m len s x : ℕ) :
    x∈boundaries s (runList k m len) ↔
    x=s ∨ x=s+len+k ∨ ∃ j<k, m.testBit j=true ∧ x=s+len+j := by
  induction k generalizing m len s with
  | zero => simp [runList,boundaries]
  | succ k ih =>
    rw [split_bits]
    by_cases hz : m%2=0
    · have hb := Nat.mod_two_eq_zero_iff_testBit_zero.mp hz
      simp [runList,hz,ih,hb,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have hb := Nat.mod_two_eq_one_iff_testBit_zero.mp (show m%2=1 by omega)
      simp only [runList,hz,if_false,boundaries,mem_insert,ih,hb,true_and,Nat.add_assoc]
      rw [Nat.add_comm 1 k]
      tauto

theorem mem_run_cuts (k m x : ℕ) :
    x∈cuts (runList k m 1) ↔ ∃ j<k, m.testBit j=true ∧ x=j+1 := by
  simp only [cuts,mem_erase,sum_runs,mem_run_boundaries,zero_add]
  constructor
  · rintro ⟨he,hs,hs'|he'|⟨j,hj,hb,hx⟩⟩
    · contradiction
    · contradiction
    · exact ⟨j,hj,hb,by omega⟩
  · rintro ⟨j,hj,hb,hx⟩
    exact ⟨by omega,by omega,Or.inr (Or.inr ⟨j,hj,hb,by omega⟩)⟩

theorem cuts_runs (k m : ℕ) :
    cuts (runList k m 1) = ((range k).filter fun j => m.testBit j).image (·+1) := by
  ext x
  simp only [mem_run_cuts,mem_image,mem_filter,mem_range]
  grind

theorem partProd_of_cut_bits {k m : ℕ} (A : List ℕ) (hp : ∀ a∈A, 0<a)
    (ht : A.sum=k+1) (hb : ∀ j<k, m.testBit j=true ↔ j+1∈cuts A) :
    Check21.partProd k m 1 = (A.map Nat.factorial).prod := by
  have hcut : cuts (runList k m 1)=cuts A := by
    ext x
    rw [mem_run_cuts]
    constructor
    · rintro ⟨j,hj,h,rfl⟩
      exact (hb j hj).mp h
    · intro hx
      have hr := cuts_range hx
      refine ⟨x-1,by omega,(hb (x-1) (by omega)).mpr ?_,by omega⟩
      simpa only [show x-1+1=x by omega] using hx
  rw [partProd_runs, cuts_injective (positive_runs k m 1 (by decide)) hp (by rw [sum_runs,ht];omega) hcut]

theorem partProd_encoded {k : ℕ} (A : List ℕ) (hp : ∀ a∈A, 0<a) (ht : A.sum=k+1) :
    Check21.partProd k (MaskCode.enc (mask A)) 1 = (A.map Nat.factorial).prod :=
  partProd_of_cut_bits A hp ht (fun j _ => MaskCode.testBit_parts A j)

/-- The normalized row/column weight becomes the registered multinomial by
multiplication by the fixed integer 21!/60480. -/
theorem weight21 {z : ℕ} (A : List ℕ) (hp : ∀ a∈A, 0<a) (ht : A.sum=21)
    (hz : z * Check21.partProd 20 (MaskCode.enc (mask A)) 1 = 60480) :
    Nat.factorial 21 / (A.map Nat.factorial).prod = 844757641728000*z := by
  rw [partProd_encoded A hp ht] at hz
  have hpos : 0<(A.map Nat.factorial).prod := by
    by_contra! hp
    rw [show (A.map Nat.factorial).prod=0 by omega, Nat.mul_zero] at hz
    contradiction
  apply Nat.div_eq_of_eq_mul_left hpos
  calc
    Nat.factorial 21 = 844757641728000*60480 := by decide
    _ = _ := by rw [←hz,Nat.mul_assoc]

end ReviewedMask

#print axioms ReviewedMask.weight21
#print axioms ReviewedMask.partProd_of_cut_bits
