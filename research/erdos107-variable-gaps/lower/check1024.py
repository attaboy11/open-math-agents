"""Check 1,024 distinct ordered obstructions to fixed horizontal grids on 33 labels."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

TEMPLATES = (
    ((0, 2, 4, 6, 7, 8), (-11, 1, 12, 0, 2, -1)),
    ((0, 1, 2, 3, 5, 7), (6, 0, -7, 1, -2, 2)),
)
LOCAL = ((0,1,2),(0,3,4),(1,3,5),(2,4,5),(0,1,3))


def area(x, y, i, j, k):
    return (x[j]-x[i])*(y[k]-y[i])-(x[k]-x[i])*(y[j]-y[i])


def wall(x):
    return ((x[1]-x[0])*(x[4]-x[3])*(x[5]-x[2])
            -(x[2]-x[1])*(x[5]-x[4])*(x[3]-x[0]))


def orientation_signature(x, y):
    code=0
    for k, labels in enumerate(combinations(range(len(x)),3)):
        value=area(x,y,*labels)
        assert value, f'collinear triple {labels}'
        code|=int(value>0)<<k
    return code


def attach(x, y, t):
    gx,gy=TEMPLATES[t]
    s=gx[1]-gx[0]
    assert gx[:3]==(0,s,2*s) and gy[2]-2*gy[1]+gy[0]==-1
    x0,x1,x2=x[-3:]
    y0,y1,y2=y[-3:]
    h=x1-x0
    alpha=-(y2-2*y1+y0)
    assert h>0 and x2-x1==h and alpha!=0
    slope=y1-y0-alpha*(gy[1]-gy[0])
    tx=[s*x0+h*xx for xx in gx]
    ty=[s*y0+s*alpha*(yy-gy[0])+slope*xx for xx,yy in zip(gx,gy)]
    oldx,oldy=[s*z for z in x],[s*z for z in y]
    assert tx[:3]==oldx[-3:] and ty[:3]==oldy[-3:]
    return oldx+tx[3:],oldy+ty[3:]


def make(word, blocks):
    x,y=[0,1,2],[0,0,-1]
    for r in range(blocks):
        x,y=attach(x,y,(word>>r)&1)
    assert all(a<b for a,b in zip(x,x[1:]))
    # Integral original areas are at least one in absolute value when nonzero.
    # The parabola contributes 0 < Vandermonde(i,j,k) < Q.
    Q=1+(x[-1]-x[0])**3
    z=[Q*yy+xx*xx for xx,yy in zip(x,y)]
    return x,z


def check_word(word, blocks):
    x,y=make(word,blocks)
    fingerprint=0
    for r in range(blocks):
        u=x[3*r:3*r+6]
        v=y[3*r:3*r+6]
        a=[area(u,v,*t) for t in LOCAL]
        assert all(a) and a[0]*a[1]<0 and a[1]*a[2]<0 and a[2]*a[3]<0
        bit=int(a[0]*a[4]<0)
        assert wall(u)!=0 and int(wall(u)>0)==bit
        fingerprint|=bit<<r
    assert fingerprint==word
    return orientation_signature(x,y)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--blocks',type=int,default=10)
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    assert args.blocks>=1
    n=3+3*args.blocks
    words=[check_word(i,args.blocks) for i in range(1<<args.blocks)]
    assert len(set(words))==len(words)
    source=Path(__file__).read_bytes()
    encoded=''.join(str(w)+'\n' for w in words).encode()
    output=dict(point_count=n,overlapping_windows=args.blocks,
                distinct_wall_words=len(words),distinct_order_types=len(set(words)),
                verified_nonzero_areas=len(words)*n*(n-1)*(n-2)//6,
                generated_order_types_sha256=sha256(encoded).hexdigest(),
                source_sha256=sha256(source).hexdigest())
    text=json.dumps(output,indent=2)+'\n'
    if args.out:args.out.write_text(text)
    print(text,end='')


if __name__=='__main__':
    main()
