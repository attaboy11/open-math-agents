"""Verify the complete geometric provenance of a multi-new-point CNF from its point list."""
import argparse,itertools as I,json,math
from collections import Counter
from pathlib import Path
import hashlib

def parity(q):
 return -1 if sum(a>b for a,b in I.combinations(q,2))%2 else 1

def readclauses(path):
 with path.open() as f:
  for l in f:
   if l.startswith(('p','c')):continue
   r=tuple(map(int,l.split()));assert r[-1]==0;yield r[:-1]

def audit(folder):
 meta=json.loads((folder/'result.json').read_text());P=[tuple(map(int,l.split())) for l in (folder/'core.points').read_text().splitlines()]
 n=len(P);f=meta['added_points'];N=math.comb(n,2);B=N+n
 pairs={q:i for i,q in enumerate(I.combinations(range(n),2),1)}
 v={};cnt=f*B
 for a,b,c in I.combinations(range(n+f),3):
  if c<n:
   A=P[a];D=P[b];E=P[c];det=(D[0]-A[0])*(E[1]-A[1])-(D[1]-A[1])*(E[0]-A[0]);assert det!=0
   v[a,b,c]=bool(det>0)
  elif b<n:v[a,b,c]=(c-n)*B+pairs[a,b]
  else:cnt+=1;v[a,b,c]=cnt
 base=tuple(readclauses(folder/'one.cnf'));rows=readclauses(folder/'proof.cnf')
 for i in range(f):
  for row in base:assert next(rows)==tuple(j+(i*B if j>0 else -i*B) for j in row)
 # WLOG sort labels by the first 20 signs; Aux prefix flags carry equal prefixes.
 gate=cnt+1
 for i in range(f-1):
  guard=()
  for j in range(1,21):
   a=i*B+j;b=(i+1)*B+j
   assert next(rows)==guard+(-a,b)
   gate+=1;assert next(rows)==guard+(a,b,gate)
   assert next(rows)==guard+(-a,-b,gate)
   guard=(-gate,)
 counts=Counter()
 with (folder/'origin.jsonl').open() as origins:
  for line in origins:
   row,reason=json.loads(line);assert next(rows)==tuple(row);counts[reason[0]]+=1
   assignment={abs(x):-1 if x>0 else 1 for x in row}
   def sign(a,b,c):
    q=(a,b,c);z=v[tuple(sorted(q))]
    value= (1 if z else -1) if type(z)==bool else assignment.get(z,0)
    return parity(q)*value
   if reason[0]=='gp':
    _,p,a,b,c,d=reason;g=(sign(p,a,b)*sign(p,c,d),-sign(p,a,c)*sign(p,b,d),sign(p,a,d)*sign(p,b,c))
    assert g[0]!=0 and len(set(g))==1
   elif reason[0]=='area':
    _,a,b,c,d=reason;g=(-sign(a,b,c),sign(a,b,d),sign(b,c,d),sign(c,a,d))
    assert g[0]!=0 and len(set(g))==1
   elif reason[0]=='hull':
    cycle=reason[1:];assert len(cycle)==len(set(cycle))==7
    old=[j for j in cycle if j<n];new=[j for j in cycle if j>=n]
    # All triples in CCW cyclic order makes these old vertices a strictly convex polygon.
    assert len(old)>=3 and all(sign(*q)>0 for q in I.combinations(old,3))
    def insertion(order):
     q=old[:]
     for z in order:
      s=[sign(a,b,z) for a,b in zip(q,q[1:]+q[:1])]
      if 0 in s or s.count(-1)!=1:return False
      q.insert(1+s.index(-1),z)
     return tuple(q) in (tuple(cycle[k:]+cycle[:k]) for k in range(7))
    assert any(insertion(order) for order in I.permutations(new))
   else:raise ValueError(reason)
 assert next(rows,None) is None
 dn=folder/'proof.cnf';rec=dict(source=folder.name,sha256=hashlib.sha256(dn.read_bytes()).hexdigest(),new_labels=f,base_one_copies=f*len(base),lex_clauses=60*(f-1),verified=dict(counts))
 (folder/'geometry-audit.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(rec)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('folder',type=Path);a=p.parse_args();audit(a.folder)
