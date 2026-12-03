"""Build the standalone Lean proof from the exact witnesses."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse,json
from generate import generate

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--blocks',type=int,default=82)
parser.add_argument('--width',type=int,default=128)
parser.add_argument('--out',default='Bounded.lean')
args=parser.parse_args()
T,W=args.blocks,args.width
bound=24*W*T
rows=generate(bound)
assert len(rows)==T*W
dictionary=sorted(set(rows))
idx={r:i for i,r in enumerate(dictionary)}
base=2**(len(dictionary)-1).bit_length()
blocks=[sum(idx[r]*base**j for j,r in enumerate(rows[i:i+W])) for i in range(0,len(rows),W)]
def record(r):return '.'+r[0]+''.join(' '+str(i) for i in r[1:])
text=(here/'KernelHeader.fragment').read_text()
text+='private def dictionary : Array Record := #[\n'+',\n'.join('  '+record(r) for r in dictionary)+'\n]\n\n'
text+='private def blockCode : Array ℕ := #[\n'+',\n'.join('  '+hex(b) for b in blocks)+'\n]\n\n'
text+=f"""set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def chk (j : ℕ) : Prop := checkBlock dictionary {base} {W} (1+{24*W}*j) (blockCode[j]?.getD 0) = true
"""
for j in range(T):
    text+=f"private theorem chk_{j} : chk {j} := by rfl\n"
text+=f"private theorem block_correct (j : Fin {T}) : chk j.val := by\n  obtain ⟨v,h⟩ := j\n  change chk v\n"
for j in range(T-1):
    text+=f"  by_cases h{j} : v = {j}\n  · exact h{j} ▸ chk_{j}\n"
text+=f"  have hf : v={T-1} := by omega\n  exact hf ▸ chk_{T-1}\n\n"
text+=f'''/-- The witnesses in the two branches are exactly those of the registered reduction. -/
theorem bounded (p : ℕ) (hp : p.Prime) (hm : p % 24 = 1) (hbound : p ≤ {bound}) :
    Witness p := by
  let j := p/24/{W}
  let r := p/24%{W}
  have hj : j < {T} := by dsimp [j]; omega
  have hr : r < {W} := Nat.mod_lt _ (by decide)
  have he : 1+{24*W}*j+24*r = p := by dsimp [j,r]; omega
  exact he ▸ block_sound (block_correct ⟨j,hj⟩) hr (he.symm ▸ hp)

end Erdos242Bounded

#print axioms Erdos242Bounded.bounded
'''
(here/args.out).write_text(text)
print(json.dumps(dict(bound=bound,entries=len(rows),kinds=dict(Counter(r[0] for r in rows)),dictionary=len(dictionary),bytes=len(text.encode()),sha256=sha256(text.encode()).hexdigest())))
