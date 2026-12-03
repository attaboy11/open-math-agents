"""Sample actual center subsets in rotating projections, then verify every winning weight."""
import argparse
from collections import Counter,defaultdict
from functools import cmp_to_key
from itertools import combinations
from math import gcd,comb
from pathlib import Path
import hashlib,json,random,subprocess,tempfile

HERE=Path(__file__).resolve().parent

def between_directions(points):
    normals=set()
    for (x,y),(a,b) in combinations(points,2):
        v,w=y-b,a-x
        if w<0 or (w==0 and v<0):v,w=-v,-w
        g=gcd(v,w);normals.add((v//g,w//g))
    def cmp(a,b):
        d=a[0]*b[1]-a[1]*b[0]
        return (d<0)-(d>0)
    rays=sorted(normals,key=cmp_to_key(cmp))
    after=rays[1:]+[(-rays[0][0],-rays[0][1])]
    return [(v+x,w+y) for (v,w),(x,y) in zip(rays,after)]

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def convex(points):
    pts=sorted(points)
    def half(order):
        chain=[]
        for q in order:
            while len(chain)>=2 and orient(*chain[-2:],q)<=0:chain.pop()
            chain.append(q)
        return chain
    return len(half(pts))+len(half(pts[::-1]))-2==len(pts)

def profile_brute(p):
    longest={(i,j):2 for i,j in combinations(range(len(p)),2)}
    for k in range(3,len(p)+1):
        for ids in combinations(range(len(p)),k):
            if convex([p[i] for i in ids]):longest[ids[0],ids[-1]]=k
    return ''.join(map(str,longest.values()))

def reverse_optimum(n,profile):
    # Reverse the enumeration used in C++: fix all right weights Y, then
    # maximize every left weight X simultaneously under its remaining limits.
    pairs=list(combinations(range(n),2))
    caps={ij:6-int(v) for ij,v in zip(pairs,profile,strict=True)}
    Y=[0]*n
    def visit(i):
        if i==n:
            X=[min([6-Y[a]]+[caps[a,b]-Y[b] for b in range(a+1,n)]) for a in range(n-1)]
            return sum(comb(5,k) for k in range(X[0]+1))+sum(comb(5,k) for k in range(Y[-1]+1))+sum(comb(X[a]+Y[a],X[a]) for a in range(1,n-1))
        maximum=0
        for value in range(1+min(caps[a,i] for a in range(i))):
            Y[i]=value
            maximum=max(maximum,visit(i+1))
        return maximum
    return visit(1)

def run(back,samples):
    rng=random.Random(710733)
    hist=defaultdict(Counter); signatures=defaultdict(set); audits=0;visits=0
    export=hashlib.sha256()
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'search'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'search.cpp'),'-o',str(binary)],check=True)
        for seed in range(1,25):
            points=[tuple(map(int,v.split())) for v in (back/f'core-four-{seed}.points').read_text().splitlines()]
            directions=between_directions(points)
            inputs=[]; sets=[]
            for n in list(range(2,9))+list(range(12,33)):
                for rep in range(2 if n<=8 else samples):
                    d=rng.choice(directions)
                    labels=rng.sample(range(len(points)),n)
                    proj=lambda i:points[i][0]*d[0]+points[i][1]*d[1]
                    ids=sorted(labels,key=proj)
                    assert len(set(map(proj,ids)))==n
                    p=[points[i] for i in ids]
                    inputs.append(str(n)+'\n'+''.join(f'{a} {b}\n' for a,b in p))
                    sets.append((n,p,d,ids))
            out=subprocess.run([str(binary)],input=''.join(inputs),text=True,capture_output=True,check=True).stdout
            for row,(n,p,d,ids) in zip(out.splitlines(),sets,strict=True):
                score,count,key,*weights=row.split()
                score=int(score);visits+=int(count)
                w=list(map(int,weights));X=w[::2];Y=w[1::2]
                assert all(a>=0 and b>=0 and a+b<=6 for a,b in zip(X,Y))
                assert all(X[i]+Y[j]<=6-int(v) for (i,j),v in zip(combinations(range(n),2),key,strict=True))
                assert score==sum(comb(5,k) for k in range(X[0]+1))+sum(comb(5,k) for k in range(Y[-1]+1))+sum(comb(X[i]+Y[i],X[i]) for i in range(1,n-1))
                if n<=8:
                    assert key==profile_brute(p)
                    assert score==reverse_optimum(n,key)
                    audits+=1
                else:
                    hist[n][score]+=1;signatures[n].add(key)
                    export.update(f'{seed} {d} {ids} {row}\n'.encode())
                    if score>=33:raise RuntimeError(f'Candidate: {seed} {d} {ids} {w}')
    return dict(seed=710733,samples_per_size_per_background=samples,drawings=24,subset_sizes=[12,32],
                exact_profile_audits_by_independent_hull_enumeration=audits,
                exact_score_audits_by_reverse_weight_enumeration=audits,
                search_nodes_including_small_controls=visits,
                total_center_instances=sum(sum(c.values()) for c in hist.values()),
                distinct_endpoint_profiles=sum(map(len,signatures.values())),
                maximum=max(max(c) for c in hist.values()),stream_sha256=export.hexdigest(),
                by_size={n:dict(profiles=len(signatures[n]),score_hist=dict(sorted(hist[n].items()))) for n in hist})

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('backgrounds',nargs='?',type=Path,default=HERE.parent/'search')
    p.add_argument('--samples',type=int,default=24)
    args=p.parse_args()
    print(json.dumps(run(args.backgrounds,args.samples),indent=2))
