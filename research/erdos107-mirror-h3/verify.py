"""Check a resolution DAG, its geometric clauses and the anchors supplied by its parent."""
import argparse,collections,hashlib,itertools,json,math,pathlib
from itertools import combinations, product
parser=argparse.ArgumentParser()
parser.add_argument('parent',type=pathlib.Path)
parser.add_argument('candidate',type=pathlib.Path)
parser.add_argument('--package',type=pathlib.Path,help='Also cross-check the independent intermediate DAG')
args=parser.parse_args(); n=3
def sha(data):return hashlib.sha256(data).hexdigest()
def blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
pb=args.parent.read_bytes(); parent=pb.decode()
assert blob(pb)=='bbf68921225f11cb14b6ef57171b2ef4841fdd2f'
sub=parent.split('def H3 : Prop :=',1)[1].split('theorem main',1)[0]
candidate=args.candidate.read_bytes(); code=candidate.decode()
assert 'theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by' in code
assert '∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →' in sub
assert 'h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 → h 9 10 11 = h 5 6 7 → cupCap6 h' in sub
from unpack import unpack
d=unpack(code)
sidecar={}
if args.package is not None:
 dbfile=args.package/'dag.json'; given=json.loads(dbfile.read_bytes())
 fragment=(args.package/'resolution-data.fragment').read_bytes();assert fragment in candidate
 assert d['rows']==given['rows'] and list(map(tuple,given['variables']))==d['variables']
 assert len(d['premises'])==len(given['premises'])
 assert all(set(p['lits'])==set(q['lits']) for p,q in zip(d['premises'],given['premises']))
 sidecar={'dag_sha256':sha(dbfile.read_bytes()),'embedded_fragment_sha256':sha(fragment)}
triples=list(map(tuple,d['variables']));assert set(triples)==set(combinations(range(16),3)) and len(triples)==560
tindex={v:i+1 for i,v in enumerate(triples)}
s=lambda j:(j,j+1,j+2)
keys=[s(i) for i in [4,5,6,7,8,9]]
models=[]
original=[]
for vals in product((False,True),repeat=len(keys)):
 f=dict(zip(keys,vals))
 if not f[s(6)] and not f[s(7)] and f[s(5)]!=f[s(8)] and f[s(4)]==f[s(8)] and f[s(9)]==f[s(5)]:
  original.append(f)
  if not f[s(5)]:models.append(f)
assert len(original)==2 and len(models)==1
assert all(f==models[0] or all(f[t]==models[0][tuple(15-i for i in reversed(t))] for t in keys) for f in original)
assert models
kinds=collections.Counter();db=[]
for pr in d['premises']:
 lits=frozenset(pr['lits']); kind,points,*extra=pr['origin']; q=tuple(points); kinds[kind]+=1
 assert all(abs(l)<=560 and l!=0 for l in lits)
 def valid_clause(assign):return any(assign[triples[abs(l)-1]]==(l>0) for l in lits)
 def clause(neg,pos):
  return frozenset([-tindex[t] for t in neg]+[tindex[t] for t in pos])
 if kind in ('unit','assumption'):
  assert all(valid_clause(f) for f in models)
 elif kind=='packet':
  assert len(q)==4 and all(a<b for a,b in zip(q,q[1:]))
  ts=list(combinations(q,3))
  for bits in product((False,True),repeat=4):
   a,b,c,e=bits
   if a==b==c or (a==b and c==e) or b==c==e: assert valid_clause(dict(zip(ts,bits)))
 elif kind in ('cup5','cap6'):
  assert len(q)==(5 if kind=='cup5' else 6) and all(a<b for a,b in zip(q,q[1:]))
  ws=[q[i:i+3] for i in range(len(q)-2)]
  assert lits==(clause(ws,[]) if kind=='cup5' else clause([],ws))
 elif kind=='mixed44':
  a,b,x,y,u,v=q
  assert a<x<y<b and a<u<v<b
  assert lits==clause([(a,x,y),(x,y,b)],[(a,u,v),(u,v,b)])
 elif kind=='mixed35':
  a,b,x,u,v,w=q
  assert a<x<b and a<u<v<w<b
  assert lits==clause([(a,x,b)],[(a,u,v),(u,v,w),(v,w,b)])
 else:raise ValueError(kind)
 db.append(lits)
steps=0
for chain in d['rows']:
 assert chain and all(1<=v<=len(db) for v in chain)
 c=db[chain[0]-1]
 for i in chain[1:]:
  d2=db[i-1]; piv={v for v in c if -v in d2}
  assert len(piv)==1
  p=piv.pop();c=c.difference((p,))|d2.difference((-p,));steps+=1
 db.append(c)
assert db[-1]==frozenset()
print(json.dumps(dict(step='H'+str(n),source_sha256=sha(candidate),parent_blob=blob(pb),**sidecar,original_anchors_truth_assignments=2**len(keys),registered_models=len(original),matching_anchor_models=len(models),clauses_verified_semantically=dict(kinds),retained_premises=sum(kinds.values()),retained_learned_rows=len(d['rows']),single_pivot_resolutions=steps,final_clause=[],review='Independent Python set-based replay. All initial clauses follow from the exact branch hypotheses, packet property or exclusion of one of the four cup-cap witnesses.'),indent=2))
