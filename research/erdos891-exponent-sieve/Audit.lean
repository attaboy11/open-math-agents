import ExponentWindow
import OddCenters
open ArithmeticFunction Finset
open scoped ArithmeticFunction.omega
example {M u v : ℕ} (hM : 90000 ≤ M) (shape : M = 9*(2^u*3^v)^4) (hu : 0 < u)
    (hg : 1 < (2*u).gcd (2*v+1) ∨ 1 < (4*u-1).gcd (4*v+2) ∨ 1 < (4*u).gcd (4*v+1)) :
    ∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m := SevenWindow.window_of_exponent_gcd hM shape hu hg
#print axioms OMA.solution
#print axioms SevenWindow.coprime_of_prime_pred_smooth
#print axioms SevenWindow.three_left_witnesses
#print axioms SevenWindow.window_of_exponent_gcd
#print axioms SevenWindow.window_odd_center
