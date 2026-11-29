from pathlib import Path
import subprocess,sys
root=Path(__file__).parent
def clauses(p):
 n=218;out=[]
 for size,color in [(3,False),(15,True)]:
  for step in range(1,1+(n-1)//(size-1)):
   for a in range(n-(size-1)*step):
    out.append([((t*step+a)+1)*(1 if color else -1) for t in range(size)])
 return out+[[-(i+1)] for i in range(108,p)]+[[p+1],[-218]]
if __name__=='__main__':
 for pp in range(120,123):
  cs=clauses(pp);(root/f'case{pp}.cnf').write_text(f'p cnf 218 {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cs))
