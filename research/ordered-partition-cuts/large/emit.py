"""Translate the published December 3 rank-32 mass census into core Lean literals."""

from math import lcm
from pathlib import Path
import sys


def rows(path):
    return [list(map(int, line.split())) for line in path.read_text().splitlines()]


def generate(directory):
    ratio_data = sorted(rows(directory / "rank32.ratios.tsv"))
    groups = rows(directory / "rank32.groups.tsv")
    assert [j for j, _, _ in ratio_data] == list(range(253))
    assert len(groups) == 1725 and all(len(row) == 11 for row in groups)
    assert all(0 <= j < 253 for row in groups for j in row[2:])
    assert all(0 < a < 1024 and 0 < b < 16384 for _, a, b in ratio_data)

    common = lcm(*(b for _, _, b in ratio_data))
    words = [a + (b << 10) for _, a, b in ratio_data]
    ratio_word = sum(word << (24 * i) for i, word in enumerate(words))
    prefix = """import Std

/-! Exact clipped mass at (32, 23) for the supplied grouped census. -/
namespace OrderedPartitionMass32

-- A ratio occupies 24 bits: a 10-bit numerator and a 14-bit denominator.
"""
    source = [prefix, f"def ratioTable : Nat := 0x{ratio_word:x}",
              f"def scale : Nat := {common}"]
    source.append("""
def ratioNum (i : Nat) : Nat := (ratioTable >>> (24*i)) % 1024
def ratioDen (i : Nat) : Nat := (ratioTable >>> (24*i+10)) % 16384
def scaledRatio (i : Nat) : Nat := ratioNum i * (scale / ratioDen i)

theorem exactRatios (i : Fin 253) :
    0 < ratioNum i ∧ 0 < ratioDen i ∧
      scaledRatio i * ratioDen i = scale * ratioNum i := by decide +revert +kernel

def capNum : Nat := 110523711088219292
def capDen : Nat := 110339065093984667

-- The nine little-endian one-byte entries index the conductance ratios.
abbrev Group := Nat × Nat × Nat

def ratioSum : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, codes => scaledRatio (codes % 256) + ratioSum n (codes / 256)

def codesValid : Nat → Nat → Bool
  | 0, codes => codes == 0
  | n+1, codes => codes % 256 < 253 && codesValid n (codes / 256)

structure Totals where
  classes : Nat
  columns : Nat
  coarseWeight : Nat
  raw : Nat
  clipped : Nat
  uncappedColumns : Nat
  valid : Bool
deriving DecidableEq

def zero : Totals := ⟨0, 0, 0, 0, 0, 0, true⟩
def plus (u v : Totals) : Totals :=
  ⟨u.classes + v.classes, u.columns + v.columns, u.coarseWeight + v.coarseWeight,
   u.raw + v.raw, u.clipped + v.clipped, u.uncappedColumns + v.uncappedColumns,
   u.valid && v.valid⟩

def measure (g : Group) : Totals :=
  let (count, v, codes) := g
  let b := ratioSum 9 codes
  let weight := count * v
  let lim := scale * capDen
  let capped := capNum * b
  ⟨1, count, weight, weight*b, weight*min lim capped,
   if capped < lim then count else 0,
   count > 0 && v > 0 && codesValid 9 codes⟩

def batch (gs : List Group) : Totals := gs.foldl (fun acc g => plus acc (measure g)) zero
""")
    chunk_size = 48
    cap_num = 110523711088219292
    cap_den = 110339065093984667
    lookup = [a*(common//b) for _, a, b in ratio_data]
    names = []
    all_sums = [0]*6
    for start in range(0, len(groups), chunk_size):
        num = start//chunk_size
        names.append(f"batch{num}")
        data = []
        sums = [0]*6
        for count, v, *ids in groups[start:start+chunk_size]:
            packed = sum(j << (8*i) for i, j in enumerate(ids))
            data.append(f"  ({count}, {v}, 0x{packed:x})")
            b = sum(lookup[j] for j in ids)
            lim = common*cap_den
            vals = (1, count, count*v, count*v*b, count*v*min(lim,cap_num*b),
                    count if cap_num*b < lim else 0)
            for i,value in enumerate(vals):
                sums[i] += value
                all_sums[i] += value
        source.append(f"def batch{num} : List Group := [\n" + ",\n".join(data) + "]")
        numeral = ", ".join(map(str, sums))
        source.append(f"private theorem result{num} : batch batch{num} = "
                      f"⟨{numeral}, true⟩ := by decide +kernel")
    source.append("def census : List (List Group) := [" + ", ".join(names) + "]")
    source.append("""
def totals : Totals := (census.map batch).foldl plus zero

theorem censusTotal : totals =
  ⟨1725, 20160075, 112813343931, 110661531594 * scale,
    110661531594 * (scale * capDen), """ + str(all_sums[5]) + """, true⟩ := by
  unfold totals census
  simp only [List.map_cons, List.map_nil, """ + ", ".join(f"result{i}" for i in range(len(names))) + """]
  decide +kernel

def clippedMass : Rat := (totals.clipped : Rat) / ((scale*capDen : Nat) : Rat)
def rawMass : Rat := (totals.raw : Rat) / (scale : Rat)

theorem massBalance : clippedMass = 110661531594 ∧ rawMass = 110661531594 := by
  unfold clippedMass rawMass
  rw [censusTotal]
  decide +kernel

#print axioms exactRatios
#print axioms censusTotal
#print axioms massBalance
end OrderedPartitionMass32
""")
    return "\n\n".join(source)


if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    sys.stdout.write(generate(base))
