"""Verify each eight-disk base path and every uniform cyclic Hanoi route schema."""
import json
from pathlib import Path

def check(condition, message):
    if not condition: raise ValueError(message)

def expanded(code, n):
    return (code[:2]*n)[:n-5]+code[2:]

def drop_largest(code, parity):
    # The last element of the alternating part is at index n-6.
    return code[:2]+code[parity]+code[2:-1]

def symmetry_pair(s,t):
    # Each equivalence is an explicit board rotation, optionally after reversing
    # a walk and reversing the cyclic peg labels together.
    def turns(word,k,sign):
        return ''.join(str((k+sign*int(a))%4) for a in word)
    return min((turns(s,-int(s[0]),1),turns(t,-int(s[0]),1)),
               (turns(t,int(t[0]),-1),turns(s,int(t[0]),-1)))

def verify(policy,base_paths):
    base=policy['base_n']; parity=base%2
    rules=policy['rules']
    check(base==8 and len(rules)==2,'initial level or parity')
    check(len(base_paths)==len(rules[parity])==len(policy['base_values']),'base arity')
    for p,rr in enumerate(rules):
        keys=[(r['source'],r['target']) for r in rr]
        check(len(keys)==len(set(keys)),'repeated endpoint pair')
        check(keys[policy['root'][p]]==('0'*7,'1'*7),'wrong tower')
        for r in rr:
            src,dst=r['source'],r['target']; g=r['gates']; j=r['cost']
            check(all(len(w)==7 and set(w)<=set('0123') for w in (src,dst,*g)),'bad code')
            k=int(src[-1]); check(j==(int(dst[-1])-k)%4 and j==len(g),'wrong crossing count')
            for v,w in enumerate(g):
                blocked={str((k+v)%4),str((k+v+1)%4)}
                check(set(w).isdisjoint(blocked),'gate blocks its crossing')
            words=[drop_largest(src,p),*g,drop_largest(dst,p)]
            pairs=[symmetry_pair(a,b) for a,b in zip(words,words[1:]) if a!=b]
            actual=[(rules[1-p][i]['source'],rules[1-p][i]['target']) for i in r['children']]
            check(pairs==actual,'child closure')
    for i,(path,rule,cost) in enumerate(zip(base_paths,rules[parity],policy['base_values'])):
        s=list(expanded(rule['source'],base)); t=expanded(rule['target'],base)
        check(len(path)==cost,f'base length {i}')
        for disk in map(int,path):
            check(0<=disk<base,'invalid disk')
            a=s[disk]; b=str((int(a)+1)%4)
            check(all(p!=a and p!=b for p in s[:disk]),f'illegal base move {i}')
            s[disk]=b
        check(''.join(s)==t,f'base endpoint {i}')
    root_path=base_paths[policy['root'][parity]]
    check(root_path.count(str(base-1))==1,'the eight-disk root must cross once')
    return len(rules[0]),len(rules[1]),len(base_paths),sum(map(len,base_paths))

if __name__=='__main__':
    p=Path(__file__).resolve().parent
    print('even rules, odd rules, eight-disk paths, elementary base moves:',
          verify(json.loads((p/'policy.json').read_text()),json.loads((p/'base_paths.json').read_text())))
