"""Rebuild the final DIMACS from exact geometry witnesses, without a SAT search."""
import argparse
import json
from pathlib import Path

def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('case',type=Path);a=parser.parse_args();d=a.case
 meta=json.loads((d/'result.json').read_text());fresh=meta['added_points'];n=meta['old_points'];geo=meta['geom_variables']
 with (d/'one.cnf').open() as f:hdr=f.readline().split();B=int(hdr[2]);base=[tuple(map(int,l.split()[:-1])) for l in f]
 extra=[]
 for i in range(fresh):
  extra.extend(tuple(j+(i*B if j>0 else -i*B) for j in row) for row in base)
 # The sentinel geo+1 is deliberately absent from the clauses.
 gate=geo+1
 for i in range(fresh-1):
  g=()
  for k in range(1,21):
   x=i*B+k;y=(i+1)*B+k;extra.append(g+(-x,y));gate+=1
   extra.append(g+(x,y,gate));extra.append(g+(-x,-y,gate));g=(-gate,)
 assert len(extra)==meta['base_clauses'] and gate==meta['gates']
 with (d/'proof.cnf').open('w') as out:
  print('p cnf',gate,len(extra)+meta['lazy_clauses'],file=out)
  for row in extra:print(*row,0,file=out)
  with (d/'origin.jsonl').open() as f:
   for row in f:
    literals,reason=json.loads(row);print(*literals,0,file=out)
if __name__=='__main__':main()
