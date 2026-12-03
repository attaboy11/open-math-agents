import Std

namespace SixPackets

/-- Four ordered triple signs change at most once. True denotes positive orientation. -/
def packet (a b c d : Bool) : Bool :=
  (a == b && b == c) || (a == b && c == d) || (b == c && c == d)

def check (p i j k l : Nat) : Bool :=
  packet (p.testBit i) (p.testBit j) (p.testBit k) (p.testBit l)

/-- The fifteen four-label packets, using lexicographic triple indices, least significant first. -/
def valid (p : Nat) : Bool :=
  check p 16 17 18 19 &&
  check p 13 14 15 19 &&
  check p 11 12 15 18 &&
  check p 10 11 13 16 &&
  check p 10 12 14 17 &&
  check p 7 8 9 19 &&
  check p 5 6 9 18 &&
  check p 4 5 7 16 &&
  check p 4 6 8 17 &&
  check p 2 3 9 15 &&
  check p 1 2 7 13 &&
  check p 1 3 8 14 &&
  check p 0 1 4 10 &&
  check p 0 2 5 11 &&
  check p 0 3 6 12

/-- Only check constraints that become fully visible on appending this prefix's final bit.
Each prefix is read from most significant to least significant bit. -/
def stage : Nat → Nat → Bool
  | 4, p => check p 0 1 2 3
  | 7, p => check p 0 1 2 6
  | 9, p => check p 0 1 4 7
  | 10, p => check p 0 1 3 6 && check p 0 2 4 7
  | 13, p => check p 0 1 2 12
  | 15, p => check p 0 1 4 13
  | 16, p => check p 0 1 3 12 && check p 0 2 4 13
  | 18, p => check p 0 1 7 13
  | 19, p => check p 0 1 6 12 && check p 0 2 7 13
  | 20, p => check p 0 1 4 10 && check p 0 2 5 11 && check p 0 3 6 12
  | _, _ => true

def good : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, p => good n (p / 2) && stage (n + 1) p

def prefixes : Nat → List Nat
  | 0 => [0]
  | n + 1 => ((prefixes n).flatMap fun q => [2 * q, 2 * q + 1]).filter (stage (n + 1))

/-- Exhaustiveness uses the two possible extensions of the prefix obtained by removing the final bit. -/
theorem mem_prefixes (n p : Nat) : p ∈ prefixes n ↔ p < 2^n ∧ good n p = true := by
  induction n generalizing p with
  | zero => simp [prefixes, good]
  | succ n ih =>
    simp only [prefixes, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, ih, good, Bool.and_eq_true, Nat.pow_succ]
    constructor
    · rintro ⟨⟨q, ⟨hlt, hg⟩, hp | hp⟩, hs⟩
      all_goals have heq : p / 2 = q := by omega
      all_goals exact ⟨by omega, heq ▸ hg, hs⟩
    · rintro ⟨hlt, hg, hs⟩
      exact ⟨⟨p / 2, ⟨by omega, hg⟩, by omega⟩, hs⟩

/-- Reading a full prefix is equivalent to the fifteen ordinary packet checks. -/
theorem good_iff_valid (p : Nat) : good 20 p = valid p := by
  simp only [good, stage, valid, check, Nat.testBit_div_two, Nat.reduceAdd,
    Bool.true_and, Bool.and_true, Bool.and_assoc]

theorem mem_candidates (p : Nat) : p ∈ prefixes 20 ↔ p < 2^20 ∧ valid p = true := by
  rw [mem_prefixes, good_iff_valid]

theorem prefixes_sorted (n : Nat) : (prefixes n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [prefixes]
  | succ n ih =>
    apply List.Pairwise.filter
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a ha
      simp
    · apply ih.imp
      intro a b hab x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      omega

theorem prefixes_nodup (n : Nat) : (prefixes n).Nodup :=
  (prefixes_sorted n).imp (fun h => Nat.ne_of_lt h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem candidate_count : (prefixes 20).length = 908 := by decide +kernel

#print axioms mem_candidates
#print axioms candidate_count

end SixPackets
