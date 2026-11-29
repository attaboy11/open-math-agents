import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

namespace OMA.S_oeis_a358074

/-- `a n` is the number of pairs `(x, k)` of natural numbers with `k ≥ 1` and `x ^ 2 + k ! = n`,
i.e. the number of ways to write `n` as a perfect square plus a factorial, counting `x ^ 2` and
`(-x) ^ 2` once and `0!`, `1!` once. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n.sqrt + 1) ×ˢ Finset.Icc 1 n).filter
    fun p => p.1 ^ 2 + p.2.factorial = n).card

end OMA.S_oeis_a358074
