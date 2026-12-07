from pathlib import Path
from argparse import ArgumentParser
p=ArgumentParser();p.add_argument('dest',type=Path);arg=p.parse_args()
indices=list(range(0,5467,256))
parts=['import Join',*(f'import Squares{i}' for i in indices),'','namespace AntisigmaSearch.SparseGap']
for i in reversed(indices):
    width=min(256,5467-i)
    if i+width==5467:
        parts.append(f'private theorem through{i} : NoGap {i} {5467-i} := B{i}.excludes')
    else:
        parts.append(f'private theorem through{i} : NoGap {i} {5467-i} := join (a:={i}) (l:={width}) (r:={5467-i-width}) B{i}.excludes through{i+width}')
parts+=['','theorem no_gap_three {n : ℕ} (hp : 0<n) (hn : n≤29886160) :','    OMA.S_oeis_a231364.antisigma (n+3) ≠ OMA.S_oeis_a231364.antisigma n :=','  finish through0 hp hn','end AntisigmaSearch.SparseGap','#print axioms AntisigmaSearch.SparseGap.no_gap_three','']
(arg.dest/'AllThree.lean').write_text('\n'.join(parts))
