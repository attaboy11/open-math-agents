"""Independent deterministic replay for #83584 H1. Outputs path-specific terminal certificates."""
from collections import Counter
from functools import cache
from math import prod
import hashlib
import json
import sys

PINS = {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367}
WITNESS = 4845823

@cache
def composite(n):
    if n == 0:
        return True
    if any(p < n and n % p == 0 for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47]):
        return True
    return n < 2**64 and (pow(2,n-1,n) != 1 % n or n>3 and pow(3,n-1,n)!=1 % n)

def win(op, N):
    sums={1}
    for p in op:
        sums.update(p*s for s in tuple(sums) if p*s<=N)
    prod23=1
    vd=set()
    while prod23<=N:
        for d in sums:
            step=d*prod23
            if step>N:continue
            top=step << (N//step).bit_length()
            if top < 2*N:vd.add(top-1)
        prod23*=23
    return sorted(vd)

def replay(contradiction=False):
    stats=Counter();depth_max=0;h=hashlib.sha256();leaves=[]; states=[]; positive_seen=Counter();max_window=0
    def go(path, X, Y, N, cands):
        nonlocal depth_max, max_window
        depth_max=max(depth_max,len(path)+1);max_window=max(max_window,N)
        stats['states']+=1
        P=prod(X);S=prod(p+1 for p in X)
        op=sorted(p for p in X if p!=5 and all((a+1)%p for a in X))
        if 16927 in X: positive_seen['includes16927']+=1
        if 16927 in Y: positive_seen['excludes16927']+=1
        sub=0;zpower=1
        while zpower<=N:zpower*=23;sub+=1
        left=(2**64+1)*(23**32+1)*S*(N+1)**(len(op)+sub)*zpower
        right=2*2**64*23**32*P*(N-1)**len(op)*max(0,N-3)**sub*(zpower-3)
        reason=''
        if 2*P<=S:reason='upper'
        elif N>=5 and left<right:reason='lower'
        elif PINS & Y:reason='missing'
        elif not contradiction and WITNESS in X:reason='forced'
        state=[path,N,','.join(map(str,sorted(X))),','.join(map(str,sorted(Y)))]
        if reason:
            states.append([*state,reason]);stats[reason]+=1;leaves.append((path,N,reason));h.update(f'{path}:{N}:{reason}\n'.encode());return
        if len(path)>130:raise ValueError(f'branch remains open at {path} lowest {N}')
        v=next((a for a in cands if a not in X and a not in Y and not composite(a)),None)
        if v is None:
            states.append([*state,"window"]);m=2*N-1;go(path+'W',X,Y,m,win(op,m))
        else:
            states.append([*state,"split "+str(v)]);ns=X|{v};nop=sorted(p for p in ns if p!=5 and all((a+1)%p for a in ns))
            go(path+'+',ns,Y,v,win(nop,v));go(path+'-',X,Y|{v},N,[a for a in cands if a>v]);
    startabsent={23,WITNESS} if contradiction else {23};go('',{3,5},startabsent,3,win([],3))
    output=dict(counts=stats,max_depth=depth_max,max_window=max_window,visits_16927=positive_seen,leaf_sha256=h.hexdigest());
    if len(sys.argv)>1:
        from pathlib import Path
        statefile=Path(sys.argv[1]+('-contradiction' if contradiction else '-positive')+'-states.tsv')
        statefile.write_text('path\tlower\tpresent\tabsent\taction\n'+''.join('\t'.join(map(str,st))+'\n' for st in states))
        output['state_file_sha256']=hashlib.sha256(statefile.read_bytes()).hexdigest()
        Path(sys.argv[1]+('-contradiction' if contradiction else '-positive')+'.tsv').write_text('path\tlower\treason\n'+''.join(f'{a}\t{b}\t{c}\n' for a,b,c in leaves))
    return output

if __name__=='__main__':
    for v in [True, False]:print(v,json.dumps(replay(v),sort_keys=True))
