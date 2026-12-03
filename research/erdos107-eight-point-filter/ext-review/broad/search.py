"""Find a finite exact obstruction to adding two points to an old planar order type."""
import argparse
import hashlib
import itertools as it
import json
import math
import subprocess
import sys
import time
from pathlib import Path
import numpy as np
sys.path.insert(0,'/tmp/oma-pysat')
from pysat.solvers import Solver

root=Path(__file__).resolve().parent
encoder=root/"encode" if (root/"encode").is_file() else root.parent/"extension/encode"

def turn(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def convex_indices(P,q):
    q=sorted(q,key=P.__getitem__)
    def half(xs):
        h=[]
        for c in xs:
            while len(h)>1 and turn(P[h[-2]],P[h[-1]],P[c])<=0:h.pop()
            h.append(c)
        return h[:-1]
    return half(q)+half(reversed(q))

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def run(src,drop):
    out=root/(src.stem+'-d'+str(drop));out.mkdir(exist_ok=True)
    p0=[tuple(map(int,l.split())) for l in src.read_text().splitlines()];P=[p for i,p in enumerate(p0) if i!=drop];n=len(P);N=math.comb(n,2)
    pts=out/'core.points';pts.write_text(''.join('%d %d\n'%p for p in P))
    f=out/'one.cnf';enc=encoder
    subprocess.run([str(enc),str(pts),str(f)],check=True,stderr=subprocess.DEVNULL)
    pair=np.zeros((n,n),dtype=int)
    for j,(a,b) in enumerate(it.combinations(range(n),2),1):pair[a,b]=j;pair[b,a]=-j
    cnf=[]; nv=0
    for l in f.open():
        if l.startswith('p'):nv=int(l.split()[2]); continue
        cnf.append([int(i) for i in l.split()[:-1]])
    def sh(x):return nv+x if x>0 else -nv+x
    baseCount=len(cnf);cnf += [[sh(t) for t in c] for c in cnf[:]]
    de=2*nv+np.arange(n)+1
    def move(a,z):return a+np.sign(a)*z
    cnf.append([int(de[0])]) # Interchange X and Y to set this sign.
    for a,b in it.combinations(range(n),2): # [abX]=[abY]+[bXY]-[aXY].
        ix=pair[a,b]; iy=sh(ix)
        cnf.extend([[-int(ix),int(iy),int(de[b]),-int(de[a])],[int(ix),-int(iy),-int(de[b]),int(de[a])]])
    pent=[]
    for q in it.combinations(range(n),5):
        poly=convex_indices(P,q)
        if len(poly)==5:pent.append(poly)
    pent=np.array(pent);e=pair[pent,np.roll(pent,-1,axis=1)]
    # Precompute the variable tuples in each 3-term determinant identity.
    gp=[]
    for i in range(n):
        for a,b in it.combinations([j for j in range(n) if j!=i],2):
            sg=1 if turn(P[i],P[a],P[b])>0 else -1
            gp.append([sg*de[i],pair[i,a],sh(pair[i,b]),sh(pair[i,a]),pair[i,b]])
    gp=np.asarray(gp)
    qu=np.asarray(list(it.combinations(range(n),4))).T;a,b,c,d=qu
    new4=np.stack([pair[a,b],pair[c,d],pair[a,c],pair[b,d],pair[a,d],pair[b,c]],axis=1)
    tr=np.asarray(list(it.combinations(range(n),3))).T;a,b,c=tr
    new3=np.stack([pair[a,b],pair[a,c],pair[b,c],de[c],de[b],de[a]],axis=1)
    added=set();t0=time.monotonic();rounds=0
    def write(state):
        rec={'background':src.name,'deleted':drop,'solver':state,'one_clauses':baseCount,'initial_clauses':len(cnf),'lazy_clauses':len(added),'rounds':rounds,'seconds':round(time.monotonic()-t0,2),'source_points_sha256':sha(src),'old_five_gons':len(pent)}
        (out/'result.json').write_text(json.dumps(rec,indent=2)+'\n')
        if state=='UNSAT':
            with (out/'proof.cnf').open('w') as fp:
                print('p cnf',2*nv+n,len(cnf)+len(added),file=fp)
                for row in it.chain(cnf,sorted(added)):print(*row,0,file=fp)
        print(src.stem,drop,state,'round',rounds,'lazy',len(added),flush=True)
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        while sol.solve():
            rounds+=1
            val=np.zeros(2*(2*nv+n)+1,dtype=np.int8)
            for v in sol.get_model():val[v]=1;val[-v]=-1
            cuts={}
            def reject_batch(mat,filter):
                for vs in mat[filter]:
                    cl=tuple(sorted(-int(i)*int(val[i]) for i in vs))
                    if cl not in added:cuts[cl]=1
            x=val[gp]
            reject_batch(gp,(x[:,0]==-x[:,1]*x[:,2])&(x[:,0]==x[:,3]*x[:,4]))
            for field in [0,nv]:
                z=move(new4,field);e1=val[z];v=e1[:,0]*e1[:,1]
                reject_batch(z,(v==-e1[:,2]*e1[:,3])&(v==e1[:,4]*e1[:,5]))
                z=new3.copy();z[:,:3]=move(z[:,:3],field);e1=val[z];v=e1[:,0]*e1[:,3]
                reject_batch(z,(v==-e1[:,1]*e1[:,4])&(v==e1[:,2]*e1[:,5]))
            # Original five form a convex pentagon. Insert X on its one exposed edge.
            # The oriented edges of the resulting hexagon test whether Y makes seven.
            for sw in [0,1]:
                ex=move(e,sw*nv);ey=move(e,(1-sw)*nv);x=val[ex];isOne=(x<0).sum(axis=1)==1
                for k in range(5):
                    use=isOne&(x[:,k]<0)
                    if not use.any():continue
                    q=pent[use]; a=q[:,k]; b=q[:,(k+1)%5]
                    # Swap changes the sign of [a,X,Y] and [X,b,Y].
                    s=1-2*sw
                    ey6=np.column_stack((np.delete(ey[use],k,axis=1),s*de[a],-s*de[b]))
                    hit=(val[ey6]<0).sum(axis=1)==1
                    reject_batch(np.column_stack((ex[use],ey6)),hit)
            if not cuts:
                (out/'model.json').write_text(json.dumps(sol.get_model()));write('SAT_RELAXATION');return
            for clause in cuts:sol.add_clause(clause)
            added.update(cuts)
            if rounds==1 or rounds%25==0:print(src.stem,drop,'iteration',rounds,'added',len(cuts),'total',len(added),flush=True)
        write('UNSAT')
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('source',type=Path);parser.add_argument('deleted',type=int);a=parser.parse_args();run(a.source,a.deleted)
