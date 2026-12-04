import Rows
namespace GilbreathRows
open OMA.S_oeis_a358692 GilbreathPrimes

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c0 : blockGood 0 416 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c1 : blockGood 416 512 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c2 : blockGood 928 512 41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c3 : blockGood 1440 448 43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c4 : blockGood 1888 448 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c5 : blockGood 2336 512 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c6 : blockGood 2848 128 97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c7 : blockGood 2976 480 33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c8 : blockGood 3456 512 44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c9 : blockGood 3968 512 37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c10 : blockGood 4480 224 59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c11 : blockGood 4704 288 29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c12 : blockGood 4992 256 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c13 : blockGood 5248 512 34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c14 : blockGood 5760 416 51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c15 : blockGood 6176 512 37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c16 : blockGood 6688 384 47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c17 : blockGood 7072 224 81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c18 : blockGood 7296 352 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c19 : blockGood 7648 447 45 = true := by decide +kernel

private theorem use_block (nth : ∀ i < 16384, pAt i = Nat.nth Nat.Prime i)
    {lo sz r j : ℕ} (ht : lo+sz ≤ 8095) (hr1 : 0<r) (hr2 : r ≤ 97)
    (h : blockGood lo sz r = true) (hlo : lo ≤ j) (hhi : j < lo+sz) : g 97 (j+1) ≤ 2 := by
  have hx := blockGood_sound nth ht hr1 hr2 h (j-lo) (by omega)
  rwa [Nat.add_sub_of_le hlo] at hx

theorem checked (nth : ∀ i < 16384, pAt i = Nat.nth Nat.Prime i) :
    ∀ j : ℕ, j < 8192-97 → g 97 (j+1) ≤ 2 := by
  intro j hj
  by_cases h10 : j < 4480
  · by_cases h5 : j < 2336
    · by_cases h2 : j < 928
      · by_cases h1 : j < 416
        · exact use_block nth (by decide) (by decide) (by decide) c0 (by omega) (by omega)
        · exact use_block nth (by decide) (by decide) (by decide) c1 (by omega) (by omega)
      · by_cases h3 : j < 1440
        · exact use_block nth (by decide) (by decide) (by decide) c2 (by omega) (by omega)
        · by_cases h4 : j < 1888
          · exact use_block nth (by decide) (by decide) (by decide) c3 (by omega) (by omega)
          · exact use_block nth (by decide) (by decide) (by decide) c4 (by omega) (by omega)
    · by_cases h7 : j < 2976
      · by_cases h6 : j < 2848
        · exact use_block nth (by decide) (by decide) (by decide) c5 (by omega) (by omega)
        · exact use_block nth (by decide) (by decide) (by decide) c6 (by omega) (by omega)
      · by_cases h8 : j < 3456
        · exact use_block nth (by decide) (by decide) (by decide) c7 (by omega) (by omega)
        · by_cases h9 : j < 3968
          · exact use_block nth (by decide) (by decide) (by decide) c8 (by omega) (by omega)
          · exact use_block nth (by decide) (by decide) (by decide) c9 (by omega) (by omega)
  · by_cases h15 : j < 6176
    · by_cases h12 : j < 4992
      · by_cases h11 : j < 4704
        · exact use_block nth (by decide) (by decide) (by decide) c10 (by omega) (by omega)
        · exact use_block nth (by decide) (by decide) (by decide) c11 (by omega) (by omega)
      · by_cases h13 : j < 5248
        · exact use_block nth (by decide) (by decide) (by decide) c12 (by omega) (by omega)
        · by_cases h14 : j < 5760
          · exact use_block nth (by decide) (by decide) (by decide) c13 (by omega) (by omega)
          · exact use_block nth (by decide) (by decide) (by decide) c14 (by omega) (by omega)
    · by_cases h17 : j < 7072
      · by_cases h16 : j < 6688
        · exact use_block nth (by decide) (by decide) (by decide) c15 (by omega) (by omega)
        · exact use_block nth (by decide) (by decide) (by decide) c16 (by omega) (by omega)
      · by_cases h18 : j < 7296
        · exact use_block nth (by decide) (by decide) (by decide) c17 (by omega) (by omega)
        · by_cases h19 : j < 7648
          · exact use_block nth (by decide) (by decide) (by decide) c18 (by omega) (by omega)
          · exact use_block nth (by decide) (by decide) (by decide) c19 (by omega) (by omega)

end GilbreathRows
