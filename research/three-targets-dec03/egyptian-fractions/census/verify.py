"""Rebuild the guard progression, reread every witness and verify both cost comparisons."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from math import gcd, isqrt
import csv
import json

HERE=Path(__file__).resolve().parent


def sieve(top):
    flags=bytearray([1])*(top+1)
    flags[0:2]=bytes(2)
    for q in range(2,isqrt(top)+1):
        if flags[q]: flags[q*q::q]=bytes((top-q*q)//q+1)
    return [q for q in range(2,top+1) if flags[q]]


def guard_primes(bound):
    size=(bound-49)//120+1
    kept=bytearray([1])*size
    def remove_progression(target,q,keep_prime_itself=False):
        residue=((target-49)*pow(120,-1,q))%q
        if keep_prime_itself and 49+120*residue==q: residue+=q
        kept[residue::q]=bytes(len(range(residue,size,q)))
    primes=sieve(isqrt(bound+4))
    for q in primes:
        if 120%q: remove_progression(0,q,True)
    prime_count=sum(kept)
    # At p≡49 mod120, (p+1)/2 and p+4 are both 1 mod 4. The number of
    # 3 mod 4 prime factors with multiplicity is even, so if there is any,
    # the smallest is at most sqrt(p+4). Neither integer is divisible by 3.
    bad=[q for q in primes if q%4==3 and 120%q]
    for q in bad:remove_progression(-1,q)
    first_guard=sum(kept)
    for q in bad:remove_progression(-4,q)
    return prime_count,first_guard,[49+120*j for j,valid in enumerate(kept) if valid]


def divisors(value,primes):
    n=value;ds=[1]
    for q in primes:
        if q*q>n:break
        if n%q==0:
            powers=[]
            k=1
            while n%q==0:
                n//=q;k*=q;powers.append(k)
            ds.extend(h*d for h,d in product(powers,ds.copy()))
    if n>1:ds+=[n*d for d in ds]
    return ds


def main():
    ap=ArgumentParser()
    ap.add_argument('--limit',type=int,default=100_000_000)
    ap.add_argument('--cost',type=int,default=150)
    ap.add_argument('--a-cap',type=int,default=24)
    ap.add_argument('--csv',type=Path,default=HERE/'census.csv')
    args=ap.parse_args()
    rows=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(args.csv.open())]
    n0,n1,good=guard_primes(args.limit)
    assert good==[row['p'] for row in rows]
    primes=sieve(isqrt(4*args.cost*args.limit+1)+1)
    # The finite comparator is genuinely raw: iterate EVERY square divisor c²|m
    # and test EVERY first-family constant a<=the requested cap. Each candidate
    # congruence becomes p ≡ -a/c modulo 4acd−1. For type II iterate s|4m+1.
    # Build a table over all p in the suspect progression rather than looping over
    # recorded p. This does not use the C++ maximal-c normalization.
    best=bytearray((args.limit-49)//120+1)
    first_m={}; shift_checks=0
    for m in range(1,args.cost+1):
        first_m[m]=[]
        congruences=set()
        for c in range(1,isqrt(m)+1):
            if m%(c*c):continue
            d=m//(c*c);mod=4*c*d
            ss=divisors(4*m+1,primes)
            first_m[m].append((c,d,mod,ss))
            for s in ss:congruences.add((-s%mod,mod))
            for a in range(1,args.a_cap+1):
                M=mod*a-1
                congruences.add((-a*pow(c,-1,M)%M,M))
        for residue,mod in congruences:
            g=gcd(120,mod)
            if (residue-49)%g:continue
            jump=mod//g
            start=(residue-49)//g*pow(120//g,-1,jump)%jump
            for j in range(start,len(best),jump):
                if not best[j]:best[j]=m

    @cache
    def prime_subfactors(m,p):
        return divisors(4*m*p+1,primes)
    min_hist=Counter()
    compared=0; unbounded_only=[]; largest=0; worst=[];priority=Counter()
    for row in rows:
        p,m,kind,c,d,a,k,s,q=[row[key] for key in ('p','m','kind','c','d','a','k','s','q')]
        assert m>0 and c*c*d==m and c*d>0
        if kind==1:
            assert a>0 and q==4*a*c*d-1 and (c*p+a)%q==0
        else:
            assert kind==2 and k*s==4*m+1 and (p+s)%(4*c*d)==0
        raw_bounded_m=best[(p-49)//120]
        assert raw_bounded_m==row['bounded_m']
        compared+=(m!=raw_bounded_m)
        if not raw_bounded_m:unbounded_only.append(dict(row))
        if m>largest:largest=m;worst=[]
        if m==largest:worst.append(dict(row))
        min_hist[m]+=1;priority[kind]+=1
        for small in range(1,m):
            # Test necessity at every raw c,d, missing neither proper divisors
            # nor the number itself, with arbitrary unbounded a.
            divis=prime_subfactors(small,p)
            for C,D,mod,S in first_m[small]:
                assert not any((q+1)%mod==0 for q in divis)
                assert not any((p+shift)%mod==0 for shift in S)
                shift_checks+=1
        prime_subfactors.cache_clear()
    print(json.dumps({'prime_cutoff':args.limit,'cost_cap':args.cost,'finite_fixed_a_cap':args.a_cap,
        'primes_in_49_mod_120':n0,'pass_p_plus_1_guard':n1,'pass_both_guards':len(rows),
        'positive_witnesses':len(rows),'least_cost_histogram':dict(sorted(min_hist.items())),
        'largest_minimum_cost':largest,'worst':worst,'chosen_type_counts':dict(priority),
        'raw_smaller_shapes_checked':shift_checks,
        'finite_templates_miss':unbounded_only,
        'variable_improves_least_cost_or_recovers':compared},indent=2))
if __name__=='__main__':main()
