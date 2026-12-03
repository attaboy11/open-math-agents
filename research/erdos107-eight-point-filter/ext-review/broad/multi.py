"""Geometric CNF for several new labels, with explicit forbidden assignments."""
import argparse
import itertools as it
import json
import math
import sys
import subprocess
import time
from pathlib import Path
import numpy as np
sys.path.insert(0,'/tmp/oma-pysat')
from pysat.solvers import Solver
from search import convex_indices, turn, sha, root, encoder

def run(src,drop,limit,maxcuts):
 t0=time.monotonic(); out=root/(src.stem+'-d'+'-'.join(map(str,drop)));out.mkdir(exist_ok=True)
 original=[tuple(map(int,v.split())) for v in src.read_text().splitlines()]
 P=[p for i,p in enumerate(original) if i not in drop];n=len(P);fresh=len(drop); labels=range(n+fresh)
 pts=out/'core.points';pts.write_text(''.join('%d %d\n'%p for p in P))
 c=out/'one.cnf';subprocess.run([str(encoder),str(pts),str(c)],check=True,stderr=subprocess.DEVNULL)
 base=[];B=0
 for l in c.open():
  if l.startswith('p'):B=int(l.split()[2]);continue
  base.append(list(map(int,l.split()[:-1])))
 cnf=[[s+np.sign(s).item()*f*B for s in row] for f in range(fresh) for row in base]
 pairs={p:i+1 for i,p in enumerate(it.combinations(range(n),2))}
 tab=np.zeros((n+fresh,)*3,dtype=np.int32); num=fresh*B
 signlist={}
 for q in it.combinations(labels,3):
  a,b,d=q
  if d<n:continue
  if b<n:signlist[q]=(d-n)*B+pairs[(a,b)]
  else:num+=1;signlist[q]=num
 realNum=num
 for q in it.combinations(labels,3):
  a,b,d=q; s=signlist[q] if d>=n else (realNum+1)*(1 if turn(P[a],P[b],P[d])>0 else -1)
  for r in [(a,b,d),(b,d,a),(d,a,b)]:tab[r]=s;tab[r[1],r[0],r[2]]=-s
 const=realNum+1 # This id is a sentinel, not a SAT variable.
 # Sort the new labels by the first twenty old-pair signs. The remaining labels can tie.
 # Adjacent pairs X<=Y lexicographically. Prefix equality flags are forced only when needed.
 num=const
 for f in range(fresh-1):
  pre=None
  for k in range(1,21):
   a=f*B+k;b=(f+1)*B+k
   guard=[] if pre is None else [-pre]
   cnf.append(guard+[-a,b]);num+=1
   cnf.extend([guard+[a,b,num],guard+[-a,-b,num]]);pre=num
 gp=[]; gpKeys=[]
 for q in it.combinations(labels,5):
  if q[-1]<n:continue
  for p in q:
   if p<n and q[-2]<n:continue # these follow the radial-order clauses in the base.
   a,b,c,d=[j for j in q if j!=p]
   gp.append([tab[p,a,b],tab[p,c,d],-tab[p,a,c],tab[p,b,d],tab[p,a,d],tab[p,b,c]]);gpKeys.append((p,a,b,c,d))
 gp=np.array(gp,dtype=np.int32)
 # The affine area sum is a signed linear dependence on each four-set.
 qa=[];qaKeys=[]
 for a,b,c,d in it.combinations(labels,4):
  if c<n:continue
  qa.append([-tab[a,b,c],tab[a,b,d],tab[b,c,d],tab[c,a,d]]);qaKeys.append((a,b,c,d))
 qa=np.array(qa,dtype=np.int32)
 hulls={}
 for freshCount in range(2,fresh+1):
  old=7-freshCount
  if old<3:continue
  hulls[old]=np.array([h for q in it.combinations(range(n),old) if len(h:=convex_indices(P,q))==old],dtype=np.int32)
 cuts={};rounds=0
 def result(state):
  rec={'background':src.name,'deleted':drop,'added_points':fresh,'solver':state,'old_points':n,'base_clauses':len(cnf),'lazy_clauses':len(cuts),'rounds':rounds,'seconds':round(time.monotonic()-t0,3),'points_sha256':sha(src),'gates':num,'geom_variables':realNum}
  (out/'result.json').write_text(json.dumps(rec,indent=2)+'\n')
  if state=='UNSAT':
   with (out/'proof.cnf').open('w') as f:
    print('p cnf',num,len(cnf)+len(cuts),file=f)
    for row in it.chain(cnf,sorted(cuts)):print(*row,0,file=f)
   with (out/'origin.jsonl').open('w') as f:
    for row in sorted(cuts):print(json.dumps([row,cuts[row]],separators=(',',':')),file=f)
  print(state,rounds,len(cuts),'seconds',rec['seconds'],flush=True)
 with Solver(name='cadical195',bootstrap_with=cnf) as sol:
  while sol.solve():
   rounds+=1;w=np.zeros(2*num+1,dtype=np.int8)
   for s in sol.get_model():w[s]=1;w[-s]=-1
   w[const]=1;w[-const]=-1;new={}
   def record(row,reason):
    clause=tuple(sorted({-int(z)*int(w[z]) for z in row if abs(z)!=const}))
    if clause not in cuts:new[clause]=reason
   a=w[gp];x=a[:,0]*a[:,1]
   for j in np.flatnonzero((x==a[:,2]*a[:,3])&(x==a[:,4]*a[:,5])):
    record(gp[j],('gp',*gpKeys[j]))
   a=w[qa]
   for j in np.flatnonzero((a==a[:,:1]).all(axis=1)):
    record(qa[j],('area',*qaKeys[j]))
   def seven(poly,extras,prev):
    k=poly.shape[1];X=extras[0];edges=tab[poly,np.roll(poly,-1,axis=1),X];vs=w[edges];valid=(vs<0).sum(axis=1)==1
    if not valid.any():return
    why=np.column_stack((prev,edges)) if prev is not None else edges
    if len(extras)==1:
     for j in np.flatnonzero(valid):
      ix=int(np.flatnonzero(vs[j]<0)[0])+1
      hept=[int(a) for a in poly[j]]
      hept.insert(ix,X);record(why[j],('hull',*hept))
     return
    for j in range(k):
     keep=valid&(vs[:,j]<0)
     if keep.any():
      nxt=np.insert(poly[keep],j+1,X,axis=1)
      seven(nxt,extras[1:],why[keep])
   for k,polys in hulls.items():
    for extras in it.combinations(range(n,n+fresh),7-k):
      # Both cyclic orders can supply different universally valid clauses.
      seven(polys,extras,None);seven(polys,extras[::-1],None)
   if not new:
    (out/'model.json').write_text(json.dumps(sol.get_model()));result('SAT_RELAXATION');return
   for clause in new:sol.add_clause(clause)
   cuts.update(new)
   if rounds<=2 or rounds%10==0:print('round',rounds,'new',len(new),len(cuts),'seconds',round(time.monotonic()-t0,1),flush=True)
   if maxcuts and len(cuts)>maxcuts:result('CUT_LIMIT');return
   if limit>0 and time.monotonic()-t0>limit:result('TIME_LIMIT');return
  result('UNSAT')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('deleted',type=int,nargs='+');p.add_argument('--seconds',type=int,default=120);p.add_argument('--max-cuts',type=int,default=0);a=p.parse_args();run(a.source,a.deleted,a.seconds,a.max_cuts)
