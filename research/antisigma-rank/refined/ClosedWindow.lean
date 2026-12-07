import HighSample
import Neighbors

namespace AntisigmaCensus
open OMA.S_oeis_a231364

theorem center_sound {n : ℕ} (hn : 0<n) (bound : n≤29886160)
    (ok : ∀ j, 0<j → j≤n → n≤j+4 → ordinates 4 j=true) : P n ↔ n∈hits := by
  refine ⟨?_,registered_hits⟩
  intro h
  obtain ⟨_,m,hmem,hp,ne,eq⟩ := (P_iff_four_neighborhood bound).mp h
  have hnear := Finset.mem_Icc.mp hmem
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (band_sound hp lt (by omega) (ok m hp (by omega) (by omega)) eq.symm).2
  · exact (band_sound hn gt (by omega) (ok n hn (by omega) (by omega)) eq).1

/-- These are the only registered hits in the last 57 places through the endpoint. -/
theorem last_window {n : ℕ} (lo : 29886104≤n) (hi : n≤29886160) :
    P n ↔ n=29886159 ∨ n=29886160 := by
  have h := center_sound (by omega) hi (fun j _ hle hnear =>
    block_sound 4 29886100 6 j (by omega) (by norm_num; omega) high_sample)
  rw [h]
  simp only [hits,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem registered_from_four_audits
    (complete : ∀ n : ℕ, 0<n → n≤29886160 → ordinates 4 n=true) :
    OMA.R_oeis_a231364_R1.H1 ∧ OMA.R_oeis_a231364_R1.H2 := by
  apply both_from_census
  intro n hi h
  have pos : 0<n := h.1
  exact (center_sound pos hi (fun j hj hjn _ => complete j hj (by omega))).mp h

#print axioms last_window
#print axioms registered_from_four_audits
end AntisigmaCensus
