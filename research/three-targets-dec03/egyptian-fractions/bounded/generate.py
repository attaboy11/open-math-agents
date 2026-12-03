"""Produce exact divisibility witnesses in the residue class 1 modulo 24."""
import argparse
from collections import Counter
from math import isqrt
from pathlib import Path


def divisors(n):
    return sorted(d for i in range(1, isqrt(n) + 1) if n % i == 0
                  for d in ({i, n // i}))


def generate(bound):
    count = (bound - 1) // 24 + 1
    answers = [None] * count
    answers[0] = ('small',)
    for i in range(1, count):
        p = 24 * i + 1
        for q in range(5, isqrt(p) + 1, 2):
            if p % q == 0:
                answers[i] = ('factor',q)
                break
    # Start at the cheapest c²d; across all remaining p test the same rows.
    for m in range(1, 65):
        for c in range(1, isqrt(m) + 1):
            if m % (c*c): continue
            d = m // (c*c)
            for s in divisors(4*m+1):
                for i, row in enumerate(answers):
                    if row is None and (24*i+1+s) % (4*c*d) == 0:
                        answers[i] = ('right',c,d,(4*m+1)//s,s)
            for a in range(1, 97):
                for i,row in enumerate(answers):
                    if row is None and (c*(24*i+1)+a)%(4*a*c*d-1)==0:
                        answers[i] = ('left',a,c,d)
        if all(answers):break
    missing=[(i,24*i+1) for i,row in enumerate(answers) if row is None]
    # Unbounded a at fixed c,d: if q | 4c²dp+1 and q=4acd−1 then
    # 4cd(cp+a) = (4c²dp+1)+q. Verify the original test afterward.
    for i,p in missing:
        for m in range(1,501):
            for c in range(1,isqrt(m)+1):
                if m%(c*c):continue
                d=m//(c*c)
                for q in divisors(4*m*p+1):
                    if q>=3 and (q+1)%(4*c*d)==0:
                        a=(q+1)//(4*c*d)
                        if (c*p+a)%q==0:
                            answers[i]=('left',a,c,d)
                            break
                if answers[i]:break
            if answers[i]:break
        if answers[i] is None:raise RuntimeError(f'No certificate for {p}')
    return answers


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--bound',type=int,default=100000)
    args=ap.parse_args()
    ans=generate(args.bound)
    print(len(ans),Counter(x[0] for x in ans),len(set(ans)))
