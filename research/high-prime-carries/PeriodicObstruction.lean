import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Log

namespace HighCarryDensity

/-- An unbounded set partitioned into finitely many colors has an unbounded color. -/
private theorem bounded_colors (N : Nat) (P : Nat → Nat → Prop)
    (unbounded : ∀ L, ∃ r < N, ∃ p ≥ L, P r p) :
    ∃ r < N, ∀ L, ∃ p ≥ L, P r p := by
  classical
  induction N with
  | zero => obtain ⟨_, bad, _⟩ := unbounded 0; omega
  | succ N ih =>
    by_cases last : ∀ L, ∃ p ≥ L, P N p
    · exact ⟨N, by omega, last⟩
    · obtain ⟨L, hL⟩ := Classical.not_forall.mp last
      have smaller : ∀ A, ∃ r < N, ∃ p ≥ A, P r p := by
        intro A
        obtain ⟨r, hr, p, hp, ok⟩ := unbounded (max A L)
        refine ⟨r, ?_, p, by omega, ok⟩
        by_cases eqn : r=N
        · subst r; exact False.elim (hL ⟨p, by omega, ok⟩)
        · omega
      obtain ⟨r, hr, good⟩ := ih smaller
      exact ⟨r, by omega, good⟩

/-- A fixed positive cofactor places arbitrarily large primes in any prescribed
product residue. The proof needs only Euclid's theorem, finite pigeonhole and CRT. -/
private theorem unbounded_fixed_cofactor (N c : Nat) (hN : 0 < N) :
    ∃ q, 0 < q ∧ ∀ L, ∃ p ≥ L, Nat.Prime p ∧ p*q ≡ c [MOD N] := by
  let P := fun r p : Nat => p.Prime ∧ p % N = r
  have many : ∀ L, ∃ r < N, ∃ p ≥ L, P r p := by
    intro L
    obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes L
    exact ⟨p%N, Nat.mod_lt _ hN, p, large, prime, rfl⟩
  obtain ⟨r, _, frequent⟩ := bounded_colors _ _ many
  obtain ⟨s, large, hs, hsmod⟩ := frequent (N+1)
  have co := (Nat.coprime_of_lt_prime (by omega : N≠0) (by omega : N<s) hs).symm
  let z := Nat.chineseRemainder co c 0
  let Z : Nat := z.val + N*s
  have zpos : 0 < Z := by
    dsimp [Z]; have := Nat.mul_pos hN (by omega : 0<s); omega
  have zclass : Z ≡ c [MOD N] := by
    change (z.val + N*s)%N = c%N
    simpa using (show z.val % N = c % N from z.property.1)
  have sz : s ∣ Z := Nat.dvd_add (Nat.modEq_zero_iff_dvd.mp z.property.2) (Nat.dvd_mul_left _ _)
  obtain ⟨q, quot⟩ := sz
  have hq : 0 < q := by
    by_cases eqn : q=0
    · simp [eqn] at quot; omega
    · omega
  refine ⟨q, hq, ?_⟩
  intro L
  obtain ⟨p, big, hp, hr⟩ := frequent L
  have eqn : p ≡ s [MOD N] := hr.trans hsmod.symm
  exact ⟨p,big,hp,(eqn.mul_right q).trans (quot ▸ zclass)⟩

/-- Every fixed class of t contains arbitrarily large failures of the high-prime
condition at T=t+1. The offending primes grow while their cofactor stays fixed.
This does not assert positive density for this exceptional subfamily. -/
theorem periodic_obstruction (M Q a i B : Nat) (hQ : 0<Q) (hM : i+1<M) :
    ∃ q, 0<q ∧ ∀ T₀, ∃ t p, T₀ ≤ t+1 ∧ t ≡ a [MOD Q] ∧
      Nat.Prime p ∧ B < p ∧ 2*i < p ∧
      M*(t+1) < p^(Nat.log 2 (Nat.log 2 (M*(t+1)))+2) ∧
      (M*(t+1)-1) % p = i ∧ (M*(t+1)-1-i)/p = q ∧
      ∀ j, 1 ≤ j → 2*(((M*(t+1)-1-i)/p) % p^j) < p^j := by
  let N := M*Q
  let c := M*(a+1)-1-i
  have hN : 0<N := Nat.mul_pos (by omega) hQ
  have init : M*(a+1) = c+i+1 := by
    dsimp [c]; have := Nat.mul_le_mul_left M (by omega : 1≤a+1); omega
  obtain ⟨q,hq,more⟩ := unbounded_fixed_cofactor N c hN
  refine ⟨q,hq,?_⟩
  intro T₀
  obtain ⟨p, bound, prime, pclass⟩ := more (1+B+2*i+2*q+c+M*T₀)
  have pp : 0<p := prime.pos
  have lo : p ≤ p*q := by simpa using Nat.mul_le_mul_left p hq
  have eqn := (Nat.modEq_iff_dvd' (by omega : c ≤ p*q)).mp pclass.symm
  obtain ⟨k,hk⟩ := eqn
  let t := a+Q*k
  have mass : M*(t+1) = p*q+i+1 := by
    change p*q-c=N*k at hk
    dsimp [N] at hk
    have paired : M*(t+1) = M*(a+1)+(M*Q)*k := by dsimp [t]; grind
    omega
  have big : T₀ ≤ t+1 := by
    by_cases fits : T₀ ≤ t+1
    · exact fits
    · have := Nat.mul_le_mul_left M (show t+1 ≤ T₀ by omega)
      omega
  have psq : M*(t+1)<p^2 := by
    have step := Nat.mul_le_mul_left p (show q+1 ≤ p by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    rw [Nat.pow_succ, Nat.pow_one]
    omega
  have val : (M*(t+1)-1-i)/p = q := by
    rw [mass]; simp [Nat.mul_div_cancel_left q pp]
  refine ⟨t,p,big,?_,prime,by omega,by omega,?_,?_,val,?_⟩
  · change (a+Q*k)%Q=a%Q
    simp
  · exact Nat.lt_of_lt_of_le psq (Nat.pow_le_pow_right pp (by omega))
  · rw [mass]; simp [Nat.mod_eq_of_lt (show i<p by omega)]
  · intro j hj
    have large : p ≤ p^j := by simpa using Nat.pow_le_pow_right pp hj
    rw [val, Nat.mod_eq_of_lt (by omega : q<p^j)]
    omega

end HighCarryDensity
