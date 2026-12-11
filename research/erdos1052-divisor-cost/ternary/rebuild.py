"""Rebuild primality witnesses from the paths using SymPy and PARI/GP.

Run python3 rebuild.py with gp on PATH (or set GP to the executable).
The independent verifier uses only Python's standard library.
"""
import gzip
import json
import os
from math import gcd
from pathlib import Path
import subprocess

from sympy import factorint, isprime

# Preserve the prior Lucas proofs, including its seven primes over 64 bits.
OLD_LARGE = {
    37945127666529000523013,
    109542057747661771571447,
    17307645124130559908288627,
    1716841910146256242328924544641,
    10393819190815276250780568850989337,
    743170846305411756447828504941347481129,
    19966781110160346782368664772328944885905284750420567849,
}

def build(rows):
    lucas = {}
    ecpp = {}

    def certify(n):
        if n == 2 or n in lucas or n in ecpp:
            return
        assert isprime(n), n
        if n.bit_length() <= 64 or n in OLD_LARGE:
            factors = sorted((int(p), int(k)) for p, k in factorint(n-1).items())
            for p, _ in factors:
                certify(p)
            base = next(b for b in range(2, n) if pow(b, n-1, n) == 1
                        and all(gcd(pow(b, (n-1)//p, n)-1, n) == 1
                                for p, _ in factors))
            lucas[n] = [base, factors]
        else:
            output = subprocess.check_output(
                [os.environ.get("GP", "gp"), "-fq", "-s", "128M"],
                input=f"print(primecert({n}))\n".encode())
            steps = json.loads(output)
            assert steps and steps[0][0] == n
            for p, t, s, a, xy in steps:
                if p in lucas or p in ecpp:
                    return
                q, rem = divmod(p + 1 - t, s)
                assert rem == 0
                ecpp[p] = [q, s, a, xy]
            certify(q)

    for d, path, p, u, v in rows:
        odd = d // (d & -d)
        if odd > 1:
            certify(odd)
        certify(p)
        for _, q in path:
            certify(q)
    return dict(exclusions=rows, lucas=lucas, ecpp=ecpp)


if __name__ == "__main__":
    from primality import prove
    data = json.loads(gzip.decompress(Path(__file__).with_name('ternary.json.gz').read_bytes()))
    rebuilt = build(data['exclusions'])
    proved = prove(rebuilt['lucas'], rebuilt['ecpp'])
    assert OLD_LARGE <= proved
    for d, path, p, _, _ in data["exclusions"]:
        odd = d // (d & -d)
        assert odd == 1 or odd in proved
        assert p in proved and all(q in proved for _, q in path)
    print("Rebuilt witnesses checked for", len(proved), "primes")
    if json.loads(json.dumps(rebuilt)) == data:
        print("Rebuilt Lucas and elliptic witnesses match")
    else:
        print("Primality witnesses differ. Elliptic certificates can vary by GP version.")
