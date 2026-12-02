"""Count finite-prime, finite-depth carry failures on an arithmetic progression."""
import json
from collections import Counter
from math import gcd, isqrt, prod

def low_digits_bad(residue, prime, depth, offsets):
    """Generate the project failure cylinder by low digits of the cofactor."""
    if residue % prime > offsets:
        return False
    cofactor = residue // prime
    for _ in range(depth):
        cofactor, digit = divmod(cofactor, prime)
        if 2 * digit >= prime:
            return False
    return True

def inequality_fails(n, p, depth, k):
    """Compute the registered carry inequalities directly, independently of digit tests."""
    for i in range(k + 1):
        if n % p != i or p <= 2 * i:
            continue
        cofactor = (n-i)//p
        if all(2*(cofactor % (p**j)) < p**j for j in range(1, depth+1)):
            return True
    return False

def spectrum(k, panel):
    # The coefficient at z^r counts starts failing exactly r distinct primes.
    coefficients = [1]
    for p, d in panel:
        modulus = p**(d+1)
        bad = (k+1)*((p+1)//2)**d
        good = modulus-bad
        extended = [0]*(len(coefficients)+1)
        for r, c in enumerate(coefficients):
            extended[r] += good*c
            extended[r+1] += bad*c
        coefficients = extended
    return coefficients

def verify(scale, k, panel, verify_full=True):
    moduli = [p**(d+1) for p,d in panel]
    period = prod(moduli)
    assert gcd(scale, period)==1 and scale>k+1
    assert len({p for p,_ in panel})==len(panel)
    assert all(p>2*k and p%2==1 and all(p%i for i in range(2,isqrt(p)+1)) for p,_ in panel)
    coeffs = spectrum(k, panel)
    assert sum(coeffs)==period
    for (p,d), m in zip(panel,moduli):
        local_bad = sum(low_digits_bad(a,p,d,k) for a in range(m))
        assert local_bad == (k+1)*((p+1)//2)**d
    if verify_full:
        observed = Counter(sum(inequality_fails(scale*(t+1)-1,p,d,k) for p,d in panel)
                           for t in range(period))
        assert [observed[r] for r in range(len(panel)+1)]==coeffs
    return {'M':scale,'k':k,'prime_depth_pairs':panel,'period':period,
            'counts_by_number_of_failed_primes':coeffs,'full_period_brute_force':verify_full}

if __name__=='__main__':
    results=[verify(12,2,[(5,1),(7,1),(11,1)]),
             verify(4,1,[(3,2),(5,2),(7,1)]),
             verify(18,3,[(7,1),(11,1)]),
             verify(12,2,[(5,2),(7,2),(11,2),(13,2),(17,2)],False)]
    print(json.dumps(results,indent=2))
