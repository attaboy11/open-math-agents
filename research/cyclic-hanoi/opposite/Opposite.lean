import CyclicHanoiFinite
import OMAStatements.S_oeis_a292764

/-! The opposite-peg minima for five, six and seven disks in OEIS A292764.
The signed A338089 finite certificate supplies the all-moves distance bounds.
Paul Zimmermann computed these numerical values, as credited in OEIS A292764.
The explicit opposite-peg paths below come from an independent forward breadth-first
search and are checked here using A292764's native move relation. -/

namespace HanoiOpposite
open OMA.S_oeis_a292764 OMA.S_oeis_a338089 HanoiCert HanoiData

private theorem move_iff {n : ℕ} {s t : Fin n → Fin 4} :
    Move s t ↔ Step s t := by
  constructor
  · rintro ⟨d,hit,rest,legal⟩
    refine ⟨d,fun e he => ?_,?_⟩
    · simpa only [hit] using legal e he
    · funext e
      by_cases eq : e=d
      · subst e; simpa only [Function.update_self] using hit
      · simpa only [Function.update_of_ne eq] using rest e eq
  · rintro ⟨d,legal,rfl⟩
    refine ⟨d,Function.update_self _ _ _,fun e he => Function.update_of_ne he ..,?_⟩
    intro e he
    simpa only [Function.update_self] using legal e he

private def Timed {n : ℕ} (k : ℕ) (s t : Fin n → Fin 4) : Prop :=
  ∃ f : Fin (k+1) → (Fin n → Fin 4),
    f 0 = s ∧ f (Fin.last k) = t ∧ ∀ i : Fin k, Move (f i.castSucc) (f i.succ)

private theorem timed_iff {n k : ℕ} {s t : Fin n → Fin 4} : Reach k s t ↔ Timed k s t := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro eq; exact ⟨fun _ => s,rfl,eq,Fin.elim0⟩
    · rintro ⟨f,h0,hl,_⟩; exact h0.symm.trans hl
  | succ k ih =>
    constructor
    · rintro ⟨u,hu,ht⟩
      obtain ⟨f,f0,fl,fs⟩ := ih.mp ht
      refine ⟨Fin.cons s f,by simp,by simpa [←Fin.succ_last] using fl,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f0] using move_iff.mpr hu
      · simpa [←Fin.succ_castSucc] using fs j
    · rintro ⟨f,f0,fl,fs⟩
      refine ⟨f 1,move_iff.mp ?_,ih.mpr ⟨fun i => f i.succ,rfl,?_,?_⟩⟩
      · simpa [f0] using fs 0
      · simpa [Fin.succ_last] using fl
      · intro j; exact fs j.succ

theorem opposite_iff {n k : ℕ} :
    CanTransfer n k ↔ Reach k (fun _ : Fin n => 0) (fun _ => 2) := timed_iff.symm

private theorem least_of_path {n k : ℕ} (dist : ℕ → ℕ)
    (tested : ∀ x<4^n, edgeOK n dist x = true)
    (start : dist (enc (fun _ : Fin n => 0)) = 0)
    (finish : dist (enc (fun _ : Fin n => 2)) = k)
    (up : Reach k (fun _ : Fin n => 0) (fun _ => 2)) :
    IsLeast {m | CanTransfer n m} k :=
  ⟨opposite_iff.mpr up,fun _ hj => lower_bound dist tested start finish _ (opposite_iff.mp hj)⟩

private def path5 : List (ℕ × ℕ) := [
  (0,1), (0,2), (1,6), (0,7), (1,11), (2,27), (0,24), (0,25), (1,29), (0,30), (0,31), (2,47),
  (3,111), (0,108), (0,109), (1,97), (2,113), (0,114), (0,115), (3,179), (1,183), (1,187), (4,443), (0,440),
  (0,441), (2,393), (1,397), (0,398), (2,414), (1,402), (0,403), (0,400), (3,464), (2,480), (0,481), (0,482),
  (1,486), (3,294), (0,295), (0,292), (2,308), (1,312), (1,316), (4,572), (0,573), (0,574), (3,638), (1,626),
  (1,630), (2,582), (0,583), (1,587), (0,584), (1,588), (3,652), (0,653), (0,654), (2,670), (1,658), (0,659),
  (2,675), (1,679), (1,683), (0,680), (0,681), (0,682)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem least5 : IsLeast {m | CanTransfer 5 m} 66 := by
  have path := replay_sound 0 path5 (by decide +kernel : replay 5 2 0 path5 = true)
  rw [zero_decode] at path
  exact least_of_path dist5 check5 (by decide +kernel) (by decide +kernel) path

private def path6 : List (ℕ × ℕ) := [
  (0,1), (0,2), (1,6), (0,7), (1,11), (2,27), (0,24), (0,25), (1,29), (0,30), (0,31), (2,47),
  (3,111), (0,108), (0,109), (1,97), (2,113), (0,114), (0,115), (3,179), (1,183), (1,187), (4,443), (0,440),
  (0,441), (2,393), (1,397), (0,398), (2,414), (1,402), (0,403), (0,400), (3,464), (2,480), (0,481), (0,482),
  (1,486), (3,294), (0,295), (0,292), (2,308), (1,312), (1,316), (4,572), (0,573), (0,574), (3,638), (1,626),
  (1,630), (2,582), (0,583), (0,580), (4,836), (1,840), (0,841), (1,845), (0,846), (0,847), (3,911), (2,927),
  (2,943), (5,1967), (0,1964), (0,1965), (0,1966), (1,1954), (1,1958), (0,1959), (0,1956), (0,1957), (4,1189), (2,1205),
  (0,1206), (2,1158), (0,1159), (0,1156), (3,1220), (1,1224), (0,1225), (1,1229), (0,1230), (0,1231), (5,2255), (2,2271),
  (2,2287), (4,2543), (0,2540), (0,2541), (0,2542), (1,2530), (1,2534), (3,2342), (0,2343), (0,2340), (2,2356), (1,2360),
  (1,2364), (4,2620), (0,2621), (0,2622), (3,2686), (1,2674), (1,2678), (2,2630), (0,2631), (1,2635), (0,2632), (1,2636),
  (3,2700), (0,2701), (0,2702), (2,2718), (1,2706), (0,2707), (2,2723), (1,2727), (1,2731), (0,2728), (0,2729), (0,2730)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem least6 : IsLeast {m | CanTransfer 6 m} 120 := by
  have path := replay_sound 0 path6 (by decide +kernel : replay 6 2 0 path6 = true)
  rw [zero_decode] at path
  exact least_of_path dist6 check6 (by decide +kernel) (by decide +kernel) path

private def path7 : List (ℕ × ℕ) := [
  (0,1), (0,2), (1,6), (0,7), (1,11), (2,27), (0,24), (0,25), (1,29), (0,30), (0,31), (2,47),
  (3,111), (0,108), (0,109), (1,97), (2,113), (0,114), (0,115), (3,179), (1,183), (1,187), (4,443), (0,440),
  (0,441), (2,393), (1,397), (0,398), (2,414), (1,402), (0,403), (0,400), (3,464), (2,480), (0,481), (2,497),
  (0,498), (0,499), (4,755), (1,759), (1,763), (5,1787), (0,1784), (0,1785), (0,1786), (2,1738), (2,1754), (0,1755),
  (0,1752), (0,1753), (3,1561), (1,1565), (0,1566), (1,1554), (0,1555), (0,1552), (4,1808), (2,1824), (0,1825), (2,1841),
  (0,1842), (0,1843), (5,2867), (1,2871), (1,2875), (3,2939), (0,2936), (0,2937), (0,2938), (2,2890), (2,2906), (0,2907),
  (0,2904), (0,2905), (4,2137), (1,2141), (0,2142), (1,2130), (0,2131), (0,2128), (5,3152), (2,3168), (0,3169), (2,3185),
  (0,3186), (0,3187), (3,3251), (1,3255), (1,3259), (4,3515), (0,3512), (0,3513), (2,3465), (1,3469), (1,3457), (3,3521),
  (0,3522), (0,3523), (4,3779), (1,3783), (1,3787), (2,3803), (0,3800), (1,3804), (2,3820), (0,3821), (0,3822), (6,7918),
  (1,7906), (1,7910), (3,7718), (0,7719), (1,7723), (3,7787), (0,7784), (0,7785), (5,4713), (1,4717), (1,4705), (2,4721),
  (0,4722), (1,4726), (2,4678), (0,4679), (0,4676), (4,4932), (1,4936), (1,4940), (3,5004), (0,5005), (1,4993), (3,5057),
  (0,5058), (0,5059), (6,9155), (1,9159), (1,9163), (2,9179), (0,9176), (1,9180), (2,9196), (0,9197), (0,9198), (5,10222),
  (1,10210), (1,10214), (3,10022), (0,10023), (1,10027), (3,10091), (0,10088), (0,10089), (4,9321), (1,9325), (0,9326), (1,9314),
  (0,9315), (0,9312), (2,9328), (3,9392), (0,9393), (0,9394), (1,9398), (2,9350), (0,9351), (0,9348), (3,9412), (1,9416),
  (0,9417), (1,9421), (0,9422), (0,9423), (5,10447), (2,10463), (2,10479), (4,10735), (0,10732), (0,10733), (0,10734), (1,10722),
  (1,10726), (3,10534), (0,10535), (0,10532), (2,10548), (1,10552), (1,10556), (4,10812), (0,10813), (0,10814), (3,10878), (1,10866),
  (1,10870), (2,10822), (0,10823), (1,10827), (0,10824), (1,10828), (3,10892), (0,10893), (0,10894), (2,10910), (1,10898), (0,10899),
  (2,10915), (1,10919), (1,10923), (0,10920), (0,10921), (0,10922)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem least7 : IsLeast {m | CanTransfer 7 m} 210 := by
  have path := replay_sound 0 path7 (by decide +kernel : replay 7 2 0 path7 = true)
  rw [zero_decode] at path
  exact least_of_path dist7 check7 (by decide +kernel) (by decide +kernel) path

theorem finite_values : IsLeast {m | CanTransfer 5 m} 66 ∧
    IsLeast {m | CanTransfer 6 m} 120 ∧ IsLeast {m | CanTransfer 7 m} 210 :=
  ⟨least5,least6,least7⟩

#print axioms finite_values
end HanoiOpposite
