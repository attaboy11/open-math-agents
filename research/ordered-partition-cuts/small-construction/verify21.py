"""Exact residual certificate for the (21,15) rational electrical transportation problem."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial,prod
from pathlib import Path
from collections import Counter
import argparse,gzip,json


def subsets(n,m):
    return [sum(1<<i for i in c) for c in combinations(range(n-1),m-1)]


def weight(n,mask):
    p=[0]+[i+1 for i in range(n-1) if mask&(1<<i)]+[n]
    return factorial(n)//prod(factorial(j-i) for i,j in zip(p,p[1:]))


def validate(data):
    n,k=data['n'],data['k']
    coarse=subsets(n,k);fine=subsets(n,k+1)
    coarse_index={s:i for i,s in enumerate(coarse)}
    q=data['numerators'];D=data['denominator']
    assert len(q)==len(coarse) and all(type(x) is int for x in q)
    mu=F(data['cap'])
    v=[weight(n,x) for x in coarse]
    L=[F(0) for _ in coarse];load=[F(0) for _ in coarse]
    cmin=None;fmin=None;total=0;edge_count=0
    for s in fine:
        ids=[coarse_index[s^(1<<j)] for j in range(n-1) if s&(1<<j)]
        W=weight(n,s);Z=sum(v[t] for t in ids)
        total+=W
        mean=F(sum(v[t]*q[t] for t in ids),Z)
        for t in ids:
            c=F(W*v[t],Z)
            factor=1+(mean-q[t])/D
            cmin=c if cmin is None else min(cmin,c)
            fmin=factor if fmin is None else min(fmin,factor)
            L[t]+=c
            load[t]+=c*factor
            edge_count+=1
    demand=[min(F(vt),mu*lt) for vt,lt in zip(v,L)]
    assert sum(demand)==sum(load)==total
    residual=[x-y for x,y in zip(load,demand)]
    source=sum(r for r in residual if r>0)
    error=source/cmin
    assert fmin-error>0
    # Adjacent coarse masks differ by two bits and have a common fine neighbor
    # (their union). The Johnson graph on fixed-size masks is connected.
    return {'n':n,'k':k,'fine_rows':len(fine),'coarse_columns':len(coarse),'incidences':edge_count,
            'cap':str(mu),'total_mass':total,'rounding_denominator':D,'min_conductance':str(cmin),
            'approximate_factor_lower_bound':str(fmin),'positive_residual_mass':str(source),
            'edge_error_upper_bound':str(error),'edge_error_lt_one_over':int(1/error),
            'exact_factor_gt_959_over_1000':fmin-error>F(959,1000)}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('certificate',type=Path);p.add_argument('--out',type=Path)
    args=p.parse_args();data=json.loads(gzip.decompress(args.certificate.read_bytes()));result=validate(data)
    out=json.dumps(result,indent=2)+'\n';print(out)
    if args.out:args.out.write_text(out)
