import OMAStatements.S_oeis_a085807
import Mathlib

namespace ToeplitzRows
open Finset OMA.S_oeis_a085807

/- The example is due to the present A085807 investigation. Ryser proof from the registered R1 parent, credit @cjchaffin. -/
open Finset in
/-- Ryser's inclusion-exclusion formula. The proof follows the one by
@cjchaffin in proofs/mo-513259.lean. -/
private theorem matrixPerm_eq_ryser {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixPerm A = ∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ)^(n-s.card) * ∏ i, ∑ j ∈ s, A i j := by
  classical
  let S (j : Fin n) : Finset (Fin n → Fin n) := univ.filter fun f => ∀ i, f i ≠ j
  let w (f : Fin n → Fin n) := ∏ i, A i (f i)
  have good (f : Fin n → Fin n) :
      f ∈ (univ.inf (fun j => (S j)ᶜ)) ↔ Function.Surjective f := by
    simp [S, Finset.mem_inf, Function.Surjective]
  have avoid (t : Finset (Fin n)) : t.inf S = Fintype.piFinset (fun _ : Fin n => tᶜ) := by
    ext f
    simp only [Finset.mem_inf, S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
    constructor
    · intro h i hi
      exact h (f i) hi i rfl
    · intro h j hj i he
      exact h i (he ▸ hj)
  calc
    _ = ∑ f ∈ (univ.inf (fun j => (S j)ᶜ)), w f := by
      unfold matrixPerm
      apply sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
      · intro σ _; exact (good _).mpr σ.surjective
      · intro σ _ τ _ h; exact Equiv.ext (congrFun h)
      · intro f hf
        have hb := (Finite.surjective_iff_bijective).mp ((good _).mp hf)
        exact ⟨Equiv.ofBijective f hb, mem_univ _, rfl⟩
      · intros; rfl
    _ = ∑ t ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ)^t.card • ∑ f ∈ t.inf S, w f :=
      inclusion_exclusion_sum_inf_compl _ _ _
    _ = _ := by
      apply sum_bij (fun t _ => tᶜ)
      · intros; simp
      · intro t _ s _ h; simpa using congrArg (fun v : Finset (Fin n) => vᶜ) h
      · intro s _; exact ⟨sᶜ, by simp, compl_compl s⟩
      · intro t ht
        have hc : t.card ≤ n := by simpa using card_le_univ t
        rw [avoid, show (∑ f ∈ Fintype.piFinset (fun _ : Fin n => tᶜ), w f) =
          ∏ i, ∑ j ∈ tᶜ, A i j from sum_prod_piFinset _ _]
        simp [Finset.card_compl, Nat.sub_sub_self hc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def profile : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 3 => 2
  | 5 => 6
  | 6 => 1
  | k => k
def collapsed := toeplitzMatrix 7 (fun k => if k=5 then profile 6 else profile k)

def bandCofactor (e : ℕ) (i : Fin 7) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 7),
    if Int.natAbs ((i.val : ℤ) - (σ i).val) = e then ∏ j ∈ univ.erase i, collapsed j (σ j) else 0

def marked (e : ℕ) (i : Fin 7) : Matrix (Fin 7) (Fin 7) ℤ := fun u j =>
  if u=i then (if Int.natAbs ((u.val:ℤ)-j.val)=e then 1 else 0) else collapsed u j

theorem band_marked (e : ℕ) (i : Fin 7) : bandCofactor e i = matrixPerm (marked e i) := by
  unfold bandCofactor matrixPerm
  apply sum_congr rfl
  intro σ _
  rw [← Finset.prod_erase_mul _ _ (mem_univ i)]
  have rest : (∏ j ∈ univ.erase i, marked e i j (σ j)) = ∏ j ∈ univ.erase i, collapsed j (σ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [marked, if_neg (Finset.ne_of_mem_erase hj)]
  rw [rest]
  simp only [marked,if_pos rfl]
  split <;> simp_all

theorem permutation_conditions : profile 0=0 ∧ Set.BijOn profile (Set.Ico 1 7) (Set.Ico 1 7) ∧
    (∀ j, 6<j → j<7 → profile j=j) ∧ profile 5 = 6 ∧ profile 6 < 6 := by
  refine ⟨rfl,⟨?_,?_,?_⟩,by omega,rfl,by decide⟩
  · rintro j ⟨j1,j7⟩
    interval_cases j <;> decide
  · rintro i ⟨i1,i7⟩ j ⟨j1,j7⟩
    interval_cases i <;> interval_cases j <;> decide
  · rintro j ⟨j1,j7⟩
    interval_cases j
    all_goals first | exact ⟨1,by decide,rfl⟩ | exact ⟨2,by decide,rfl⟩ | exact ⟨3,by decide,rfl⟩ |
      exact ⟨4,by decide,rfl⟩ | exact ⟨5,by decide,rfl⟩ | exact ⟨6,by decide,rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exact_cofactors : bandCofactor 6 0=508983 ∧ bandCofactor 5 0=351979 ∧ bandCofactor 5 1=351979 := by
  simp only [band_marked, matrixPerm_eq_ryser]
  decide +kernel

theorem no_pointwise_comparison :
    max (bandCofactor 5 0) (bandCofactor 5 1) < bandCofactor 6 0 ∧
    bandCofactor 6 0 ≤ bandCofactor 5 0 + bandCofactor 5 1 := by
  rw [exact_cofactors.1,exact_cofactors.2.1,exact_cofactors.2.2]
  decide

#print axioms exact_cofactors
#print axioms permutation_conditions
#print axioms no_pointwise_comparison
end ToeplitzRows
