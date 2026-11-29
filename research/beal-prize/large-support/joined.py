"""Join auxiliary modular searches with the exact two-prime log constraints."""
import argparse, hashlib, json, time
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from pathlib import Path
from search import is_prime, linear_residue, required_logs


def factors(period):
    answer = []
    for prime in range(2, period + 2):
        if not is_prime(prime) or period % (prime - 1):
            continue
        modulus = prime
        for exponent in (2, 3):
            group_exp = prime**(exponent-1)*(prime-1)
            if prime == 2 and exponent == 3:
                group_exp = 2
            if period % group_exp == 0:
                modulus = prime**exponent
        answer.append(modulus)
    return answer


def compatible(p, q, output, period, powers, roots, logs, modulus):
    # Use powers at exponents 3+i so all three nonunit sequences have stabilized.
    s2, sp, sq = (1 if a != output else -1 for a in (2,p,q))
    lp, lq = logs[p], logs[q]
    ap, bp = lp[2], lp[q%p]
    aq, bq = lq[2], lq[p%q]
    cp = (p-1)//2 if s2 == sq else 0
    cq = (q-1)//2 if s2 == sp else 0
    mp, mq = gcd(period*bp, p-1), gcd(period*bq,q-1)
    for e, v in enumerate(powers[2], 3):
        for f, w in enumerate(powers[p], 3):
            hs = roots[q].get(-sq*(s2*v+sp*w) % modulus)
            if not hs:
                continue
            right = linear_residue(period*aq, cq+bq*f-aq*e, mq)
            if right is None:
                continue
            for h in hs:
                left = linear_residue(period*ap, cp+bp*h-ap*e, mp)
                if left and (left[0]-right[0]) % gcd(left[1],right[1]) == 0:
                    return [e,f,h]
    return None


def scan(low, high, periods, output_file):
    primes = [p for p in range(low, high+1) if p>2 and is_prime(p)]
    logs = {p:required_logs(p,[2]+primes) for p in primes}
    active = [(p,q,o) for p,q in combinations(primes,2) for o in (2,p,q)]
    result = {'low':low,'high':high,'order':'2,p,q','classes':len(active),'stages':[]}
    for L in periods:
        components = factors(L)
        M = prod(components)
        rows = {p:[pow(p,e,M) for e in range(3,3+L)] for p in [2]+primes}
        inverse = {}
        for p, vs in rows.items():
            lookup = defaultdict(list)
            for e,val in enumerate(vs,3):
                lookup[val].append(e)
            inverse[p] = lookup
        remain, excluded = [], []
        for p,q,o in active:
            if compatible(p,q,o,L,rows,inverse,logs,M) is None:
                excluded.append((p,q,o))
            else:
                remain.append((p,q,o))
        result['stages'].append({'period':L, 'factors':components,'excluded':excluded})
        result['unresolved']=remain
        Path(output_file).write_text(json.dumps(result,separators=(',',':'))+'\n')
        print(f'L={L} excluded={len(excluded)} remaining={len(remain)}',flush=True)
        active=remain
        if not active:break


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--low',type=int,default=100000)
    cli.add_argument('--high',type=int,default=101000)
    cli.add_argument('--periods',type=int,nargs='+',default=[2,4,6,8,12,24,30,60,120,180,240,360,420,840])
    cli.add_argument('--out',default='joined-certificates.json')
    a=cli.parse_args();scan(a.low,a.high,a.periods,a.out)
