"""Exact, solver-free coverage check for a signed homothety in three parameters.

Split the box into full-dimensional convex polyhedra until every remaining
piece is contained in a heptagon's closed edge half-spaces. At a general-
position configuration these weak determinant inequalities are strict.
"""
import argparse
import collections
import functools
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path


def primitive(values):
    divisor = math.gcd(*values) or 1
    return tuple(x // divisor for x in values)


def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def read_witnesses(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    points = data["points"]
    movers = data["moving"]
    sign = data["scale_sign"]
    if sign not in (-1, 1) or sorted(set(movers)) != sorted(movers):
        raise ValueError("invalid motion")
    src = (path.parent.parent / "translation" / data["input"]).read_bytes()
    original = json.loads(src)
    if (original["points"] != points or original["moving"] != movers
            or sha256(src).hexdigest() != data["input_sha256"]):
        raise ValueError("source point set mismatch")
    moving = set(movers)
    if not all(0 <= i < len(points) for i in moving):
        raise ValueError("invalid moving label")

    @functools.cache
    def halfspace(i, j, k):
        labels = (i, j, k)
        m = sum(i in moving for i in labels)
        if m in (0, 3):
            return primitive((0, 0, 0, det(*(points[i] for i in labels))))
        # Put the exceptional point first by an orientation-preserving cycle.
        while (labels[0] in moving) != (m == 1):
            labels = labels[1:] + labels[:1]
        o, b, c = (points[label] for label in labels)
        wedge = b[0] * c[1] - b[1] * c[0]
        dx, dy = b[0] - c[0], b[1] - c[1]
        if m == 1:
            # det(b-o',c-o') with o'=s*o+(u,v).
            return primitive((dy*o[0]-dx*o[1], dy, -dx, wedge))
        # Divide det(s*b+(u,v)-o,s*c+(u,v)-o) by |s|, a positive
        # common factor on either signed domain.
        return primitive(tuple(sign*t for t in
                               (wedge, -dy, dx, dy*o[0]-dx*o[1])))
    witnesses = []
    for polygon in data["witnesses"]:
        if len(polygon) != 7 or len(set(polygon)) != 7 or not all(0 <= i < len(points) for i in polygon):
            raise ValueError("invalid polygon")
        rows = {halfspace(polygon[i], polygon[(i+1)%7], polygon[(i+j)%7])
                for i in range(7) for j in range(2,7)}
        if any(r[:3] == (0,0,0) and r[3] <= 0 for r in rows):
            continue
        witnesses.append(frozenset(r for r in rows if r[:3] != (0,0,0)))
    return witnesses, sign, sha256(raw).hexdigest()


def cube(bound, sign):
    xs = sorted((0, sign*bound))
    verts = [(x,y,z,1) for x in xs for y in (-bound,bound) for z in (-bound,bound)]
    return [tuple(verts[i] for i in cycle) for cycle in
            [(0,1,3,2),(4,5,7,6),(0,1,5,4),(2,3,7,6),(0,2,6,4),(1,3,7,5)]]


@functools.lru_cache(maxsize=300000)
def evaluate(p, v):
    a,b,c,d=p
    x,y,z,w=v
    return a*x+b*y+c*z+d*w


def orient2(a,b,c):
    x1,y1,w1=a
    x2,y2,w2=b
    x3,y3,w3=c
    return (x2*w1-x1*w2)*(y3*w1-y1*w3)-(y2*w1-y1*w2)*(x3*w1-x1*w3)


def cap_face(verts, plane):
    drop = next(i for i in range(3) if plane[i])
    keep = [i for i in range(3) if i!=drop]
    project = {v:(v[keep[0]],v[keep[1]],v[3]) for v in verts}
    seq = sorted(verts, key=lambda v:(Fraction(v[keep[0]],v[3]),Fraction(v[keep[1]],v[3])))
    def chain(order):
        hull=[]
        for v in order:
            while len(hull)>=2 and orient2(project[hull[-2]],project[hull[-1]],project[v]) <= 0:
                hull.pop()
            hull.append(v)
        return hull
    return tuple(chain(seq)[:-1]+chain(reversed(seq))[:-1])


def split(faces, plane):
    sides = [[],[]]
    cap = set()
    for face in faces:
        pieces = [[],[]]
        for a,b in zip(face, face[1:]+face[:1]):
            va,vb = evaluate(plane,a),evaluate(plane,b)
            if va>=0: pieces[0].append(a)
            if va<=0: pieces[1].append(a)
            if va==0: cap.add(a)
            if va*vb<0:
                # Positive homogeneous coordinates for intersection on [a,b].
                v = primitive(tuple(abs(vb)*x + abs(va)*y for x,y in zip(a,b)))
                assert evaluate(plane,v) == 0 and v[3]>0
                cap.add(v)
                for side in pieces: side.append(v)
        for i,part in enumerate(pieces):
            if len(part)>=3: sides[i].append(tuple(part))
    cut = cap_face(cap,plane)
    if len(cut)<3:
        raise RuntimeError("split is not full-dimensional on both sides")
    for side in sides: side.append(cut)
    return sides


def certify(path, max_nodes):
    polygons,sign,checksum=read_witnesses(path)
    # In each sign orthant, the closure of an arrangement chamber is pointed,
    # so it has a vertex given by three independent planes (coordinate planes
    # included). Cramer's rule bounds each coordinate there by 6*H^3.
    # Perturb toward a chamber-interior point to get strictly inside the box.
    H=max([1]+[abs(x) for w in polygons for p in w for x in p])
    bound=6*H**3+2
    seen=0
    depth_max=0
    covered=0
    planes=set().union(*polygons)
    stack=[(cube(bound,sign),polygons,0)]
    while stack:
        faces,witnesses,depth=stack.pop()
        seen+=1
        if seen>max_nodes:
            raise RuntimeError(f"node budget reached at {seen}, {len(stack)} cells pending")
        depth_max=max(depth,depth_max)
        vs=set(v for face in faces for v in face)
        status={}
        def classify(plane):
            if plane not in status:
                vals=[evaluate(plane,v) for v in vs]
                status[plane]=1 if min(vals)>=0 else -1 if max(vals)<=0 else 0
            return status[plane]
        feasible=[]
        for w in witnesses:
            rem=[]
            for p in w:
                side=classify(p)
                if side<0:
                    break
                if side==0:
                    rem.append(p)
            else:
                if not rem:
                    covered+=1
                    break
                feasible.append(rem)
        else:
            if not feasible:
                # The barycenter lies in the strict interior of this cell;
                # any accidentally degenerate triple can be perturbed there.
                sample=[sum((Fraction(v[i],v[3]) for v in vs),Fraction())/len(vs) for i in range(3)]
                return {"result":"uncovered_open_cell","interior":list(map(str,sample)),"cells":seen}
            weights=collections.Counter()
            for rem in feasible:
                for p in rem:
                    canonical = p if next(x for x in p if x)>0 else tuple(-x for x in p)
                    weights[canonical]+=(1 << 24) // len(rem)**2
            plane=max(weights, key=lambda p:(weights[p],p))
            pos,neg=split(faces,plane)
            new_w=[frozenset(w) for w in feasible]
            stack.extend([(pos,new_w,depth+1),(neg,new_w,depth+1)])
    return {"result":"covered","sha256":checksum,"witnesses":len(polygons),
            "distinct_oriented_planes":len(planes),"cells":seen,"covered_leaves":covered,
            "max_depth":depth_max,"height":H,"box_bound":bound}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("--max-nodes",type=int,default=1000000)
    args=parser.parse_args()
    print(json.dumps(certify(args.certificate.resolve(),args.max_nodes),indent=2))
