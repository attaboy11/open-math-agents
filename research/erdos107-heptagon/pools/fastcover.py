"""Exact finite multiway decision diagram for a cover by assignment patterns."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
import json,sys,time
from certify import check_line,det

def prove(data):
    o=data['options']
    n=len(o);unique={}
    for row in data['clauses']:unique.setdefault(tuple(sorted(map(tuple,row['clause']))),row)
    keys=[t for t in unique if not any(s in unique for k in range(len(t)) for s in combinations(t,k))]
    count=Counter()
    for t in keys:
        for i,k in t:count[i]+=1<<max(0,8-len(t))
    order=[i for i,_ in count.most_common()]+[i for i in range(n) if not count[i]]
    rank={i:d for d,i in enumerate(order)}
    ban=[[0]*len(c) for c in o]; win=[0]*(n+1)
    for t,term in enumerate(keys):
        bit=1<<t
        depth=1+max((rank[i] for i,k in term),default=-1)
        win[depth]|=bit
        for i,k in term:
            for other in range(len(o[i])):
                if other!=k:ban[i][other]|=bit
    for i in range(1,n+1):win[i]|=win[i-1]
    used=set()
    @lru_cache(maxsize=150000)
    def walk(depth,valid):
        hits=win[depth]&valid
        if hits:
            k=(hits & -hits).bit_length()-1;used.add(k);return True
        if not valid or depth==n:return False
        i=order[depth]
        return all(walk(depth+1,valid & ~reject) for reject in ban[i])
    assert walk(0,(1<<len(keys))-1)
    rows=[]
    for k in sorted(used):
        term=keys[k];r=unique[term];d=dict(term)
        if 'ccw' in r:
            h=r['ccw'];assert len(set(h))==len(h)==7;check_line(o,term,h)
        else:
            assert det(*[(i,o[i][d[i]]) for i in r['collinear']])==0
        rows.append(r)
    return rows,{'placements':prod(map(len,o)),'geometry_witnesses':len(rows),'nodes':walk.cache_info().misses}
if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    rows,info=prove(data);print(json.dumps(info))
    if len(sys.argv)>2:
        data['clauses']=rows;data['verification']=info
        Path(sys.argv[2]).write_text(json.dumps(data,separators=(',',':'))+'\n')
