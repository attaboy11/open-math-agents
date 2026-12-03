"""Check the 32-label table without a SAT solver, chain DP, or real coordinates."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DATA = HERE.parent


def read(name):
    return json.loads((DATA/name).read_bytes())


def alternating(table, t):
    assert len(set(t)) == 3
    swaps = (t[0]>t[1]) + (t[0]>t[2]) + (t[1]>t[2])
    return table[tuple(sorted(t))] * (-1)**swaps


def main():
    model = read('n32.json')
    assert model['n'] == 32
    signs = model['listed_signs_lex']
    assert len(signs)==4960 and set(signs)=={'+','-'}
    table = dict(zip(combinations(range(32),3), (1 if s=='+' else -1 for s in signs)))
    rules = [row['required'] for row in read('previous-rules.json')['rules']]
    triples = list(combinations(range(9),3))
    canonical = read('ringel.json')
    canon_sign = {tuple(row[:3]):row[3] for row in canonical['triples']}
    assert ''.join('+' if canon_sign[t]>0 else '-' for t in triples)==canonical['signs']
    seed = model['ringel_seed']
    labels = model['nonrealizable_subsequence']
    assert len(labels)==len(set(labels))==9 and labels==sorted(labels)
    sub = {t:table[tuple(labels[i] for i in t)] for t in triples}
    sg = ''.join('+' if sub[t]==1 else '-' for t in triples)
    assert sg == seed['ringel']
    p = list(map(int,seed['permutation'])); mask = seed['mask']
    assert sorted(p)==list(range(9)) and 0<=mask<512
    for t in triples:
        expected = alternating(canon_sign, tuple(p[i] for i in t))
        expected *= (-1)**sum((mask>>i)&1 for i in t)
        assert sub[t] == expected

    # Express the three alternating terms of [eab][ecd] - [eac][ebd] + [ead][ebc]
    # in signs read directly from the 32-label table after mapping old labels into it.
    terms = read('previous-products.json')['terms']
    balance = Counter()
    certificate = []
    old_locations = [labels[p.index(i)] for i in range(9)]
    for term in terms:
        kind,e,a,b,c,d,*_ = term['why']
        assert kind=='plucker' and term['weight']>0
        magn = {}
        for x,y,z,w,coeff in ((a,b,c,d,1),(a,c,b,d,-1),(a,d,b,c,1)):
            left,right=(e,x,y),(e,z,w)
            names=tuple(sorted([tuple(sorted(left)),tuple(sorted(right))]))
            magn[names] = coeff*alternating(table,[old_locations[t] for t in left])*alternating(table,[old_locations[t] for t in right])
        big = tuple(sorted(map(tuple,term['greater'])))
        small = tuple(sorted(map(tuple,term['less'])))
        other, = magn.keys()-{big,small}
        assert magn[small]==magn[other]==-magn[big]
        for b in big: balance[b] += term['weight']
        for b in small: balance[b] -= term['weight']
        certificate.append([magn[big],magn[small],magn[other]])
    assert len(terms)==9 and not any(balance.values())
    print("model_sha256", sha256((DATA/'n32.json').read_bytes()).hexdigest(), flush=True)
    print("witness_positions", labels, "permutation", p, "reorientation_mask", mask)
    print("matched_signed_triples",len(sub),"previous_rule_hits_on_witness",
          [r for r,rule in enumerate(rules) if all(sub[triples[abs(v)-1]]==(1 if v>0 else -1) for v in rule)])
    print("guards_(big,small,remaining)",certificate,"balanced_bracket_types",len(balance),flush=True)
    text = signs+'\n'+str(len(rules))+'\n'+''.join(' '.join(map(str,[len(row),*row]))+'\n' for row in rules)
    with TemporaryDirectory() as directory:
        binary = Path(directory)/'audit'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'audit.cpp'),'-o',str(binary)],check=True)
        subprocess.run([binary],input=text,text=True,check=True)

if __name__ == '__main__':
    main()
