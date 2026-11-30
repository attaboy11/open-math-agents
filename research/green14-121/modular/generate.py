"""Recreate the exact chunk theorems in a prepared Lean directory."""
import argparse, hashlib, json
from dataclasses import dataclass
from pathlib import Path
p=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("build", type=Path)
args=parser.parse_args()
build=args.build.resolve()
build.mkdir(parents=True,exist_ok=True)
@dataclass(slots=True)
class Tree:
    data:bytes
    start:int
    end:int
    leaves:int
    height:int
    p:int
    red:object=None
    blue:object=None

def parse(data):
    def rec(pos):
        p=data[pos]
        if p==255: return Tree(data,pos,pos+1,1,0,p)
        if p>=218:raise ValueError('invalid split point')
        l=rec(pos+1); r=rec(l.end)
        return Tree(data,pos,r.end,l.leaves+r.leaves,1+max(l.height,r.height),p,l,r)
    t=rec(0)
    if t.end!=len(data):raise ValueError('trailing nodes')
    return t

def packed(t):
    c=0; shift=0
    for x in memoryview(t.data)[t.start:t.end]:
        if x!=255:
            c |= ((x<<1)|1)<<shift
            shift+=9
        else:shift+=1
    return hex(c)


red = 1<<121; blue=(1<<217) | (8191<<108)
roots={1:(red|1<<106|1<<132,blue),2:(red|1<<106,blue|1<<132),4:(red,blue|1<<106|1<<102)}
jobs=[]; branch_modules=[]
for number,(r,b) in roots.items():
 tree=parse((p/f'H{number}.tree').read_bytes()); ns=f'OMA.W315FirstRed.Sub{number}';pieces=[]
 def block(t,r0,b0,lines):
  if t.leaves<=64:
   i=len(lines)
   name=f'c{i}'
   lines.append(f'set_option maxHeartbeats 0 in\nprivate theorem {name} : ClosedState 218 ({hex(r0)},{hex(b0)}) := k {(t.leaves-1).bit_length()} {t.height} {packed(t)}\n')
   return name
  return '(br '+str(t.p)+' '+block(t.red,r0|1<<t.p,b0,lines)+' '+block(t.blue,r0,b0|1<<t.p,lines)+')'
 def visit(t,r0,b0):
  if t.leaves<=8200:
   idx=len(pieces);mod=f'Case121P{number}S{idx}';name=f'closed{idx}'; lines=[]
   e=block(t,r0,b0,lines)
   src='import AcceptedH3\nnamespace '+ns+'.Batch'+str(idx)+'\n'+'\n'.join(lines)+'\nset_option maxHeartbeats 0 in\ntheorem '+name+f' : ClosedState 218 ({hex(r0)},{hex(b0)}) :=\n'+e+'\nend '+ns+'.Batch'+str(idx)+'\n'
   (build/(mod+'.lean')).write_text(src)
   pieces.append(mod);jobs.append((mod,t.leaves));return 'Batch'+str(idx)+'.'+name
  return '(br '+str(t.p)+' '+visit(t.red,r0|1<<t.p,b0)+' '+visit(t.blue,r0,b0|1<<t.p)+')'
 e=visit(tree,r,b);mod=f'Case121Part{number}';branch_modules.append(mod)
 (build/(mod+'.lean')).write_text(''.join('import '+v+'\n' for v in pieces)+'\nnamespace '+ns+f'\ntheorem closed : ClosedState 218 ({hex(r)},{hex(b)}) :=\n'+e+'\nend '+ns+'\n#print axioms '+ns+'.closed\n')
# Reuse the already checked H3 theorem instead of rebuilding its 58,499 leaves.
ns='OMA.W315FirstRed.WholeEndpoint121'
a=(p/'Target121.lean').read_text().split('namespace OMA.W315FirstRed',1)[1].split('end OMA.W315FirstRed',1)[0]
final=''.join('import '+v+'\n' for v in branch_modules)+'\nnamespace '+ns+'\n'+a+'\n'
final+='theorem certified : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H2 :=\n  target121_of_closed (br 106 (br 132 Sub1.closed Sub2.closed) (br 102 OMA.W315FirstRed.branchClosed Sub4.closed))\nend '+ns+'\n#print axioms '+ns+'.certified\n'
(build/'Case121Combined.lean').write_text(final)

modules=[mod for mod,_ in jobs]+branch_modules+['Case121Combined']
manifest=json.loads((p/'module-hashes.json').read_text())
for mod in modules:
 got=hashlib.sha256((build/(mod+'.lean')).read_bytes()).hexdigest()
 if got!=manifest[mod]: raise ValueError('source hash mismatch for '+mod)
(build/'modules.txt').write_text('\n'.join(modules)+'\n')
print('Verified',len(modules),'generated Lean sources.')
