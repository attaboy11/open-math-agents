"""Produce invertible integer projective maps onto the surviving affine charts."""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

here = Path(__file__).resolve().parent
full = 2**32 - 1

def dot(g, p):
    return g[0]*p[0] + g[1]*p[1] + g[2]

def determinant(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def representative(P, mask):
    for i,j in combinations(range(32),2):
        x,y=P[i]
        u,v=P[j]
        h=(y-v,u-x,x*v-y*u)
        signs=[dot(h,p) for p in P]
        for f in (1,-1):
            if any((f*signs[k]<0)!=bool(mask>>k&1) for k in range(32) if k not in (i,j)):
                continue
            # Adjust the line through i,j with affine interpolation of signs at its endpoints.
            col = 0 if x!=u else 1
            a,b = P[i][col],P[j][col]
            si,sj = 1-2*((mask>>i)&1),1-2*((mask>>j)&1)
            scale=1 if b>a else -1
            d=[0,0,scale*(b*si-a*sj)]
            d[col]=scale*(sj-si)
            big=1+max(abs(dot(d,p)) for p in P)
            g=tuple(big*f*t+s for t,s in zip(h,d))
            if any(dot(g,p)==0 or (dot(g,p)<0)!=bool(mask>>k&1) for k,p in enumerate(P)):
                raise ValueError('chosen perturbation failed')
            return g
    raise ValueError('could not locate required chart')

def main():
    entries=json.loads((here.parent/'receipt.json').read_text())['entries']
    maps={}
    for item in entries:
        for mask in item['clean_masks']:
            if mask==0:continue
            name=item['name']
            P=[tuple(map(int,l.split())) for l in (here.parent/'points'/(name+'.points')).read_text().splitlines()]
            g=representative(P,mask)
            co=next(i for i in (2,1,0) if g[i]!=0)
            indices=[i for i in range(3) if i!=co]
            det_sign=(1 if g[co]>0 else -1)*(-1)**(2-co)
            Q=[]
            for p in P:
                v=(*p,1)
                Q.append(tuple(Fraction(v[k],dot(g,p)) for k in indices))
            for i,j,k in combinations(range(32),3):
                h=determinant(P[i],P[j],P[k])
                s=-1 if sum((mask>>d)&1 for d in (i,j,k))%2 else 1
                if (det_sign*s*h>0)!=(determinant(Q[i],Q[j],Q[k])>0):
                    raise ValueError('image sign does not match mask and determinant')
            maps[name]={'mask':mask,'matrix':[[int(c==column) for c in range(3)] for column in indices]+[g],'sign_comparisons':4960}
            (here/'points'/(name+'.points')).write_text(''.join(f'{p} {q}\n' for p,q in Q))
    (here/'maps.json').write_text(json.dumps(maps,indent=2)+'\n')
    print('verified projective determinant factors for',len(maps),'charts')

if __name__=='__main__':main()
