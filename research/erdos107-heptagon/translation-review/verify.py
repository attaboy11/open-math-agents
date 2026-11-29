"""Verify a list of convex-heptagon certificates over every generic planar translation."""
import argparse
from fractions import Fraction
from functools import reduce
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import gcd,lcm
from pathlib import Path


def primitive(a,b,c):
    g=gcd(gcd(abs(a),abs(b)),abs(c)) or 1
    return (a//g,b//g,c//g)


def integer_line(a,b,c):
    denominator=lcm(a.denominator,b.denominator,c.denominator)
    return primitive(int(a*denominator),int(b*denominator),int(c*denominator))


def dot(line,p):
    a,b,c=line
    x,y,z=p
    return a*x+b*y+c*z


def cross(p,q):
    a,b,c=p
    x,y,z=q
    return primitive(b*z-c*y,c*x-a*z,a*y-b*x)


def normalize_point(p):
    p=primitive(*p)
    return tuple(-t for t in p) if p[2]<0 else p


def clip(poly,line):
    """Keep the full-dimensional part of a convex polygon in a closed half-plane."""
    vals=[dot(line,p) for p in poly]
    if max(vals)<=0:
        return []
    if min(vals)>=0:
        return poly
    out=[]
    prev=poly[-1]
    prev_val=vals[-1]
    for here,cur in zip(poly,vals):
        if (prev_val<0<cur) or (cur<0<prev_val):
            out.append(normalize_point(tuple(cur*x-prev_val*y for x,y in zip(prev,here))))
        if cur>=0:
            out.append(here)
        prev,prev_val=here,cur
    return out


def opposite(line):
    return tuple(-t for t in line)


def remove(poly,facets):
    """Subtract the interior of a convex cell, up to closed polygon boundaries."""
    remaining=poly
    keep=[]
    for line in facets:
        inside=clip(remaining,line)
        if not inside:
            return [poly]
        if inside is not remaining:
            outside=clip(remaining,opposite(line))
            if outside:
                keep.append(outside)
        remaining=inside
    return keep


def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


class Family:
    def __init__(self,data):
        self.points=[tuple(Fraction(t) for t in row) for row in data['points']]
        n=len(self.points)
        if n<7 or any(len(row)!=2 for row in self.points):
            raise ValueError('At least seven points in the plane are required')
        moving=data['moving']
        if len(set(moving))!=len(moving) or any(type(i)!=int or not 0<=i<n for i in moving):
            raise ValueError('Invalid moving labels')
        self.moving=set(moving)
        self.lines={}
        for i,j,k in combinations(range(n),3):
            p,q,r=[self.points[x] for x in (i,j,k)]
            s=int(j in self.moving)-int(i in self.moving)
            t=int(k in self.moving)-int(i in self.moving)
            ax,ay=q[0]-p[0],q[1]-p[1]
            bx,by=r[0]-p[0],r[1]-p[1]
            self.lines[i,j,k]=integer_line(s*by-t*ay,t*ax-s*bx,ax*by-ay*bx)
        self.witnesses=data.get('witnesses',[])
        for w in self.witnesses:
            if len(w)!=7 or len(set(w))!=7 or any(type(i)!=int or not 0<=i<n for i in w):
                raise ValueError('A witness must consist of seven distinct valid labels')

    def ordered_line(self,i,j,k):
        key=tuple(sorted((i,j,k)))
        line=self.lines[key]
        return opposite(line) if ((i>j)+(j>k)+(i>k))%2 else line

    def shape(self,w):
        # Every oriented polygon edge has all other vertices strictly to its left.
        lines=set()
        for j,i in enumerate(w):
            k=w[(j+1)%7]
            for other in w:
                if other==i or other==k:continue
                line=self.ordered_line(i,k,other)
                if line[:2]==(0,0):
                    if line[2]<=0:return None
                else:lines.add(line)
        return sorted(lines)

    def translated(self,u,v):
        return [(x+u,y+v) if i in self.moving else (x,y) for i,(x,y) in enumerate(self.points)]

    def direct(self,u,v):
        """Enumerate convex subsets by adding labels in order and testing each hull."""
        points=self.translated(u,v)
        n=len(points)
        perm=sorted(range(n),key=points.__getitem__)
        sign={}
        for i,j,k in combinations(range(n),3):
            d=orient(points[i],points[j],points[k])
            if not d:return {'general_position':False,'collinear':[i,j,k]}
            for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:sign[a,b,c]=d>0;sign[c,b,a]=d<0
        def boundary(ids):
            lower=[]
            upper=[]
            for i in ids:
                while len(lower)>=2 and not sign[lower[-2],lower[-1],i]:lower.pop()
                lower.append(i)
                while len(upper)>=2 and sign[upper[-2],upper[-1],i]:upper.pop()
                upper.append(i)
            return lower[:-1]+upper[:0:-1]
        counts=[0]*8
        def grow(start,ids):
            for ix in range(start,n):
                v=ids+[perm[ix]]
                counts[len(v)]+=1
                if len(v)>=4:
                    hull=boundary(v)
                    if len(hull)<len(v):continue
                    if len(v)==7:return hull
                if len(v)+n-1-ix>=7:
                    result=grow(ix+1,v)
                    if result:return result
            return None
        root=grow(0,[])
        return {'general_position':True,'heptagon':root,'tested_seven_point_subsets':counts[7],
                'all_remaining_subsets_pruned_by_nonconvex_subsets':root is None}

    def verify(self):
        empty=[k for k,v in self.lines.items() if v==(0,0,0)]
        if empty:return {'status':'family_has_no_general_position_placement','fixed_collinear_triple':empty[0]}
        shapes=[self.shape(w) for w in self.witnesses]
        lines={l for shape in shapes if shape is not None for l in shape}
        height=max((abs(n) for l in lines for n in l), default=1)
        B=2*height*height+2*height+3
        box=[(-B,-B,1),(B,-B,1),(B,B,1),(-B,B,1)]
        cells=[box]
        peak=1
        for index,shape in enumerate(shapes):
            if shape is None:continue
            domain=box
            for line in shape:
                domain=clip(domain,line)
                if not domain:break
            if not domain:continue
            # Only supporting lines which contain a true boundary edge can cut the domain.
            facets=[line for line in shape if any(dot(line,p)==dot(line,q)==0 and p!=q
                    for p,q in zip(domain,domain[1:]+domain[:1]))]
            cells=[piece for cell in cells for piece in remove(cell,facets)]
            peak=max(peak,len(cells))
            if not cells:
                return {'status':'covers_every_general_position_translation','used_prefix':index+1,
                        'maximum_remaining_cells':peak,'integer_bounding_box_halfwidth':str(B)}
        poly=cells[0]
        p=poly[0];q=poly[1]
        r=next(x for x in poly[2:] if dot(cross(p,q),x)!=0)
        T=1
        while True:
            loc=tuple(p[i]+T*q[i]+T*T*r[i] for i in range(3))
            if all(dot(l,loc)!=0 for l in self.lines.values()):break
            T+=1
        u,v=Fraction(loc[0],loc[2]),Fraction(loc[1],loc[2])
        assert all(s is None or not all(dot(l,loc)>0 for l in s) for s in shapes)
        direct=self.direct(u,v)
        assert direct['general_position']
        return {'status':'uncovered_general_position_translation','translation':[str(u),str(v)],
                'remaining_positive_area_cells':len(cells),'maximum_remaining_cells':peak,
                'direct_hull_check':direct}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('--at',nargs=2,metavar=('U','V'),help='test one exact rational placement by direct hull enumeration')
    args=parser.parse_args()
    payload=args.input.read_bytes()
    family=Family(json.loads(payload,parse_float=Fraction))
    ret=family.direct(*(Fraction(s) for s in args.at)) if args.at else family.verify()
    print(json.dumps({'sha256':sha256(payload).hexdigest(),'points':len(family.points),
                      'witnesses':len(family.witnesses),**ret},indent=2))

if __name__=='__main__':main()
