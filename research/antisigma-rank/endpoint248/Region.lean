import CachedEndpoint
namespace AntisigmaSearch.Endpoint
open OMA.S_oeis_a231364
theorem regional {a b : ℕ} (lo : 29885909 ≤ a) (hi : b < 29885909+256)
    (ab : a < b) (gap : b ≤ a+4) :
    (antisigma a = antisigma b ↔ a=29886159 ∧ b=29886160) := by
  let i : Fin 256 := ⟨a-29885909, by omega⟩
  let j : Fin 256 := ⟨b-29885909, by omega⟩
  let d : Fin 5 := ⟨b-a, by omega⟩
  have ea : 29885909+(a-29885909)=a := Nat.add_sub_cancel' lo
  have eb : 29885909+(b-29885909)=b := Nat.add_sub_cancel' (lo.trans ab.le)
  have ed : a-29885909+(b-a)=b-29885909 := (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel ab.le lo)
  have hi : 0 < d.val := by dsimp only [d]; omega
  have he : i.val + d.val < 256 := by dsimp only [i,d]; omega
  have ha := keyEq i
  have hb := keyEq j
  have ht := raw i d hi he
  dsimp only [i,j,d] at ha hb ht
  rw [ea] at ha
  rw [eb] at hb
  rw [ed] at ht
  rw [ha,hb,ht]
  clear ha hb ht
  omega

theorem wantedInLast248 {n : ℕ} (lo : 29885909+4 ≤ n) (hi : n ≤ 29886160) :
    P n ↔ n = 29886159 ∨ n = 29886160 := by
  constructor
  · rintro ⟨hn,k,hk,ne,eq⟩
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · have gap := all_mates_within_four (n:=k) (k:=n) hk (by omega) eq.symm
      have pair := (regional (by omega) (by omega) hlt gap).mp eq
      omega
    · have gap := all_mates_within_four (n:=n) (k:=k) hn hi eq
      have pair := (regional (by omega) (by omega) hgt gap).mp eq.symm
      omega
  · have pair := (regional (a:=29886159) (b:=29886160) (by decide) (by decide) (by decide) (by decide)).mpr ⟨rfl,rfl⟩
    rintro (rfl | rfl)
    · exact ⟨by decide, 29886160, by decide, by decide, pair.symm⟩
    · exact ⟨by decide, 29886159, by decide, by decide, pair⟩
end AntisigmaSearch.Endpoint
