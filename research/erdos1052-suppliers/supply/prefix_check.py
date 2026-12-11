"""Independent integer verifier of the extension after the forced prefix through 31.
Inputs are derived in the adjacent proof, including the 8193 lower bound for q0.
"""
from math import prod
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without optimization")

CAP = 1 << 110

def admissible(q):
    # Only a failed test rejects a value. Composite survivors are harmless.
    return all(pow(b,q-1,q) == 1 for b in (2,3,5,7))

def root(q):
    q1 = q - 1
    if q % 8192 != 1:
        return False
    # If q divides 3^(2^k)+1 then 2^(k+1) divides q-1.
    power = 4096
    while (q1 % (2*power)) == 0:
        if pow(3,power,q) == q-1:
            return True
        power *= 2
    return False

def subsets(front,hi):
    # Enumerate every product of an allowed subset without pruning by
    # candidate residues. Keep the unused primes directly, without masks.
    if not front:
        yield 1, ()
        return
    p, rest = front[-1], front[:-1]
    for value,left in subsets(rest,hi):
        yield value, left+(p,)
    if 2*p <= hi:
        for value,left in subsets(rest,hi//p):
            yield value*p, left

def run(extra):
    seed = [5,7,11,13,19,31,extra]
    # Track the entire prefix ratio F/2 without cancelling factors.
    front = tuple(sorted(set(seed)-{5,7}))
    stack = [(31,front,False,prod(p+1 for p in seed),2*prod(seed))]
    calls = tested = found = largest = maxfront = 0
    hist = Counter()
    while stack:
        last,front,spent,num,den = stack.pop()
        calls += 1
        if num >= den:
            continue
        hist[last.bit_length()] += 1
        maxfront = max(maxfront,len(front))
        lo = max(last+2, 1+den//(den-num))
        hi = ((2*len(front)+8)*den)//(den-num)
        largest = max(largest, hi)
        assert hi < CAP
        for y,unused in subsets(front,hi):
            # Try all powers of two in the admissible interval
            multiple = (lo+y-1)//y
            X = y << max(1, (multiple-1).bit_length())
            while X <= hi:
                assert X >= lo
                q = X-1
                if q%3 == 1:
                    tested += 1
                    if admissible(q):
                        stack.append((q,unused+(q,),spent,num*X,den*q))
                X *= 2
            # The sole possible new supplier within this range has v2(q+1)=1.
            if not spent and hi >= 8194:
                X = 6*y
                while X <= hi:
                    if X >= lo and root(X-1):
                        tested += 1
                        if admissible(X-1):
                            found += 1
                            stack.append((X-1,unused,True,num*X,den*(X-1)))
                    X *= 3
    print("extra",extra,"nodes",calls,"max width",maxfront,"max upper",largest,"root candidates surviving",found)
    print("upper bit length",largest.bit_length(),"largest accepted prefix bit length",max(hist))
    print(sorted(hist.items()))
    return calls

if __name__ == '__main__':
    assert run(17) == 123695
    assert run(23) == 27933
