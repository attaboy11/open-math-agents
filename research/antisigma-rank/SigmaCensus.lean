import OMAReductions.R_oeis_a231364_R1

namespace AntisigmaCensus
open OMA.S_oeis_a231364 Finset ArithmeticFunction

theorem ant_sigma {n : ℕ} (hn : 0<n) :
    antisigma n + sigma 1 n = (n+1)*n/2 := by
  have divs : (Icc 1 n).filter (fun i => i ∣ n) = n.divisors := by
    ext i
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,hn.ne'⟩
    · intro h
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,Nat.le_of_dvd hn h.1⟩,h.1⟩
  have split := sum_filter_add_sum_filter_not (Icc 1 n) (fun i => i ∣ n) id
  rw [divs] at split
  rw [sigma_one_apply,add_comm]
  change (∑ d∈n.divisors, id d) + (∑ i∈(Icc 1 n).filter (fun i=> ¬i∣n),id i) = _
  rw [split]
  have he : (∑ d∈Icc 1 n, id d) = ∑ d∈range (n+1), id d := by
    apply sum_subset
    · intro d hd
      exact mem_range.mpr (by have := (mem_Icc.mp hd).2; omega)
    · intro d hd hnd
      simp only [mem_range] at hd
      simp only [mem_Icc,not_and] at hnd
      change d=0
      omega
  rw [he]
  simpa [id] using sum_range_id (n+1)

private theorem product_sigma {m n a b : ℕ} (hc : m.Coprime n)
    (hm : sigma 1 m = a) (hn : sigma 1 n = b) : sigma 1 (m*n) = a*b := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,hm,hn]

private theorem prime_power_sigma {p e a : ℕ} (hp : p.Prime)
    (h : (∑ j ∈ range (e+1), p^j) = a) : sigma 1 (p^e) = a :=
  (sigma_one_apply_prime_pow hp).trans h

theorem sig1 : sigma 1 1 = 1 :=
  (isMultiplicative_sigma.map_one : sigma 1 1 = 1)

theorem sig5 : sigma 1 5 = 6 :=
  (prime_power_sigma (e:=1) (a:=6) (p:=5) (by norm_num) (by decide +kernel))

theorem sig8585 : sigma 1 8585 = 11016 :=
  (product_sigma (m:=5) (n:=1717) (by decide +kernel) (prime_power_sigma (e:=1) (a:=6) (p:=5) (by norm_num) (by decide +kernel)) (product_sigma (m:=17) (n:=101) (by decide +kernel) (prime_power_sigma (e:=1) (a:=18) (p:=17) (by norm_num) (by decide +kernel)) (prime_power_sigma (e:=1) (a:=102) (p:=101) (by norm_num) (by decide +kernel))))

theorem sig16119 : sigma 1 16119 = 24200 :=
  (product_sigma (m:=81) (n:=199) (by decide +kernel) (prime_power_sigma (e:=4) (a:=121) (p:=3) (by norm_num) (by decide +kernel)) (prime_power_sigma (e:=1) (a:=200) (p:=199) (by norm_num) (by decide +kernel)))

theorem sig29886159 : sigma 1 29886159 = 39848216 :=
  (product_sigma (m:=3) (n:=9962053) (by decide +kernel) (prime_power_sigma (e:=1) (a:=4) (p:=3) (by norm_num) (by decide +kernel)) (prime_power_sigma (e:=1) (a:=9962054) (p:=9962053) (by norm_num) (by decide +kernel)))

theorem sig2 : sigma 1 2 = 3 :=
  (prime_power_sigma (e:=1) (a:=3) (p:=2) (by norm_num) (by decide +kernel))

theorem sig6 : sigma 1 6 = 12 :=
  (product_sigma (m:=2) (n:=3) (by decide +kernel) (prime_power_sigma (e:=1) (a:=3) (p:=2) (by norm_num) (by decide +kernel)) (prime_power_sigma (e:=1) (a:=4) (p:=3) (by norm_num) (by decide +kernel)))

theorem sig8586 : sigma 1 8586 = 19602 :=
  (product_sigma (m:=2) (n:=4293) (by decide +kernel) (prime_power_sigma (e:=1) (a:=3) (p:=2) (by norm_num) (by decide +kernel)) (product_sigma (m:=81) (n:=53) (by decide +kernel) (prime_power_sigma (e:=4) (a:=121) (p:=3) (by norm_num) (by decide +kernel)) (prime_power_sigma (e:=1) (a:=54) (p:=53) (by norm_num) (by decide +kernel))))

theorem sig16120 : sigma 1 16120 = 40320 :=
  (product_sigma (m:=8) (n:=2015) (by decide +kernel) (prime_power_sigma (e:=3) (a:=15) (p:=2) (by norm_num) (by decide +kernel)) (product_sigma (m:=5) (n:=403) (by decide +kernel) (prime_power_sigma (e:=1) (a:=6) (p:=5) (by norm_num) (by decide +kernel)) (product_sigma (m:=13) (n:=31) (by decide +kernel) (prime_power_sigma (e:=1) (a:=14) (p:=13) (by norm_num) (by decide +kernel)) (prime_power_sigma (e:=1) (a:=32) (p:=31) (by norm_num) (by decide +kernel)))))

theorem sig29886160 : sigma 1 29886160 = 69734376 :=
  (product_sigma (m:=16) (n:=1867885) (by decide +kernel) (prime_power_sigma (e:=4) (a:=31) (p:=2) (by norm_num) (by decide +kernel)) (product_sigma (m:=5) (n:=373577) (by decide +kernel) (prime_power_sigma (e:=1) (a:=6) (p:=5) (by norm_num) (by decide +kernel)) (product_sigma (m:=397) (n:=941) (by decide +kernel) (prime_power_sigma (e:=1) (a:=398) (p:=397) (by norm_num) (by decide +kernel)) (prime_power_sigma (e:=1) (a:=942) (p:=941) (by norm_num) (by decide +kernel)))))

private theorem from_sigma {n s t : ℕ} (hn : 0<n) (hs : sigma 1 n=s)
    (he : t+s=(n+1)*n/2) : antisigma n=t := by
  apply Nat.add_right_cancel (m := s)
  exact (congrArg (antisigma n + ·) hs.symm).trans ((ant_sigma hn).trans he.symm)

theorem value1 : antisigma 1 = 0 :=
  from_sigma (by decide) sig1 (by decide +kernel)

theorem value2 : antisigma 2 = 0 :=
  from_sigma (by decide) sig2 (by decide +kernel)

theorem pair1 : antisigma 1=antisigma 2 := value1.trans value2.symm

theorem value5 : antisigma 5 = 9 :=
  from_sigma (by decide) sig5 (by decide +kernel)

theorem value6 : antisigma 6 = 9 :=
  from_sigma (by decide) sig6 (by decide +kernel)

theorem pair5 : antisigma 5=antisigma 6 := value5.trans value6.symm

theorem value8585 : antisigma 8585 = 36844389 :=
  from_sigma (by decide) sig8585 (by decide +kernel)

theorem value8586 : antisigma 8586 = 36844389 :=
  from_sigma (by decide) sig8586 (by decide +kernel)

theorem pair8585 : antisigma 8585=antisigma 8586 := value8585.trans value8586.symm

theorem value16119 : antisigma 16119 = 129894940 :=
  from_sigma (by decide) sig16119 (by decide +kernel)

theorem value16120 : antisigma 16120 = 129894940 :=
  from_sigma (by decide) sig16120 (by decide +kernel)

theorem pair16119 : antisigma 16119=antisigma 16120 := value16119.trans value16120.symm

theorem value29886159 : antisigma 29886159 = 446591224981504 :=
  from_sigma (by decide) sig29886159 (by decide +kernel)

theorem value29886160 : antisigma 29886160 = 446591224981504 :=
  from_sigma (by decide) sig29886160 (by decide +kernel)

theorem pair29886159 : antisigma 29886159=antisigma 29886160 := value29886159.trans value29886160.symm

end AntisigmaCensus
