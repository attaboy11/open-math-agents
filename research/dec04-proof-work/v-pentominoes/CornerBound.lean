import OMAReductions.R_oeis_a214294_R2

/-! Public consequences of diptobiswas's registered corner certificate, PR 149898.
The parent's two lemmas are private. Resolve the full names Lean generated for
that exact module; these macros perform name resolution only. -/
namespace A214294Corner
open OMA.S_oeis_a214294

local macro "parentProfile" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `OMAReductions.R_oeis_a214294_R2 `VPentominoCorner.profile)
local macro "parentArea" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `OMAReductions.R_oeis_a214294_R2 `VPentominoCorner.area)

theorem tile_upper {n : ℕ} (hn : 18 ≤ n) {F : Finset (Finset (ℕ × ℕ))}
    (pack : IsPacking n F) : F.card ≤ (n^2 - 8)/5 :=
  (parentProfile (by omega : 17 ≤ n) pack).2.1 hn

theorem area_identity {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (pack : IsPacking n F) :
    (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id).card + 5 * F.card = n^2 :=
  parentArea pack

theorem eight_holes {n : ℕ} (hn : 18 ≤ n) {F : Finset (Finset (ℕ × ℕ))}
    (pack : IsPacking n F) :
    8 ≤ (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id).card := by
  have upper := tile_upper hn pack
  have area := area_identity pack
  have square : 8 ≤ n^2 := by nlinarith
  omega

#print axioms eight_holes
end A214294Corner
