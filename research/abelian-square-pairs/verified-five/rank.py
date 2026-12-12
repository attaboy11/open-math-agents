"""For a fixed number of defective pairs and fixed signs, construct exact Presburger
inequalities for the abelian squares witnessed in that pair alignment by even
cuts or odd cuts centered in a defective pair. This gives a lower bound on all
abelian squares, not an equality with total types of the uncompressed word."""
import ctypes, time, itertools
from collections import defaultdict
Z=ctypes.CDLL("libz3.so.4")
P=ctypes.c_void_p; S=ctypes.c_char_p
Z.Z3_mk_config.restype=P
Z.Z3_mk_context.argtypes=[P];Z.Z3_mk_context.restype=P
Z.Z3_del_context.argtypes=[P]
Z.Z3_eval_smtlib2_string.argtypes=[P,S]; Z.Z3_eval_smtlib2_string.restype=S
def solve(q,limit=6000):
 ctx=Z.Z3_mk_context(Z.Z3_mk_config())
 z=lambda q:Z.Z3_eval_smtlib2_string(ctx,q.encode()).decode().strip()
 t=time.time()
 out=z(f'(set-option :timeout {limit})\n'+q)
 if out=='sat':out+=' '+z('(get-model)')
 Z.Z3_del_context(ctx)
 return out,round(time.time()-t,3)
def term(op,*a):return '('+op+' '+' '.join(map(str,a))+')'
def plus(*x):return term('+',*x)
def sub(x,y):return term('-',x,y)
def half(x):return term('div',x,2)
def fold(op,x,*r):
 if not r:return x
 return term(op,x,fold(op,*r))
def mn(*x):return fold('mn',*x)
def mx(*x):return fold('mx',*x)
def smt(s,klo=4,special=True,exact=False):
 r=len(s)
 q=['(set-logic QF_LIA)',
    '(define-fun mn ((a Int)(b Int)) Int (ite (<= a b) a b))',
    '(define-fun mx ((a Int)(b Int)) Int (ite (<= a b) b a))']
 def define(name,v):
  q.append(f'(define-fun {name} () Int {v})');return name
 g=[f'g{i}'for i in range(r+1)]
 for v in g+['k']:
  q.extend([f'(declare-const {v} Int)',f'(assert (>= {v} 0))'])
 q.append(f'(assert (>= k {klo}))')
 q.append(f'(assert (= {plus(*g,r)} (+ (* 2 k) 1)))')
 if special and r%2==0 and all(x==1 for x in s):
  q.append(f'(assert (> {plus(*(g[:r//2]+g[r//2+1:]))} 0))')
 p=[define(f'p{i}',plus(i,*g[:i+1]))for i in range(r)]
 C=defaultdict(list); num=0
 def interval(z,l,h):
  nonlocal num
  C[z].append((define(f'l{num}',l),define(f'h{num}',h)));num+=1
 interval(0,1,half(mx(*g)))
 for i in range(r):
  for j in range(i,r):
   x=p[i];y=plus(p[j],1);L=g[i];R=g[j+1]
   a=sub(x,L);b=plus(y,R)
   for w in range(i,j+2):
    z=sum(s[i:j+1])
    if sum(s[i:w])==sum(s[w:j+1]):
     c=a if w==i else plus(p[w-1],1);d=b if w==j+1 else p[w]
     interval(z,mx(half(plus(sub(y,x),1)),sub(c,x),sub(y,d)),
                 mn(half(sub(b,a)),sub(d,a),sub(b,c)))
    if w<=j and sum(s[i:w])==sum(s[w+1:j+1]):
     interval(z,mx(sub(p[w],x),sub(p[j],p[w])),
                 mn(sub(p[w],a),sub(b,plus(p[w],1))))
 sizes=[]
 for z,B in C.items():
  size="s"+str(len(sizes))
  sizes.append(size)
  q.append(f'(declare-const {size} Int)')
  q.append(f'(assert (>= {size} 0))')
  for i,(l,h) in enumerate(B):
   rank="r"+h
   q.append(f'(declare-const {rank} Int)')
   q.append(f'(assert (and (>= {rank} 0) (<= {rank} {size}) (>= {rank} (- (+ {h} 1) {l}))))')
   for j,(ll,hh) in enumerate(B):
    if i==j:continue
    q.append(f'(assert (or (<= {h} {hh}) (>= (- {rank} r{hh}) (- {h} {hh})) (>= (- {rank} r{hh}) (- (+ {h} 1) {l}))))')
 q=[line for line in q if line.startswith('(declare') or line.startswith('(define') or line.startswith('(set')] + [line for line in q if line.startswith('(assert')]
 q += [f'(assert (<= {plus(*sizes)} k))','(check-sat)']
 return '\n'.join(q)
def pats(r):
 for a in itertools.product([1,-1],repeat=r-1):
  s=(1,)+a
  if s>=tuple(v*s[-1] for v in s[::-1]): yield s
if __name__=='__main__':
 import argparse, pathlib
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('r',nargs='*',type=int,default=[4])
 ap.add_argument('--timeout',default=120000,type=int,help='Solver limit per instance in ms')
 ap.add_argument('--minimum-k',default=4,type=int)
 ap.add_argument('--directory',type=pathlib.Path,default=pathlib.Path('smt'))
 args=ap.parse_args(); args.directory.mkdir(exist_ok=True)
 success=True
 for r in args.r:
  for signs in pats(r):
   pat=''.join('p' if i==1 else 'm' for i in signs)
   q=smt(signs,klo=args.minimum_k,exact=True)
   (args.directory/(pat+'.smt2')).write_text(q+'\n')
   out,t=solve(q,args.timeout)
   success&=(out=='unsat')
   print(pat,t,out,flush=True)
 raise SystemExit(0 if success else 1)
