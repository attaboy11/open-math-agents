"""Find and verify the first small integer-coordinate example at tree distance one."""
from functools import cache
from itertools import combinations, product


def classify(points):
    @cache
    def orientation(i,j,k):
        a,b,c=points[i],points[j],points[k]
        turn=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
        return 1 if turn>0 else -1 if turn<0 else 0

    if any(orientation(*q)==0 for q in combinations(range(len(points)),3)):
        return None

    @cache
    def best(start,stop):
        if stop-start==1: return 0,start,[]
        values=[]
        for mid in range(start+1,stop):
            left,left_tree,left_errors=best(start,mid)
            right,right_tree,right_errors=best(mid,stop)
            for sign in (1,-1):
                errors=[]
                for i,j,k in combinations(range(start,stop),3):
                    if i<mid<=k and orientation(i,j,k)!=sign*(1 if j<mid else -1):
                        errors.append((i,j,k))
                values.append((left+right+len(errors),[sign,left_tree,right_tree],left_errors+right_errors+errors))
        return min(values,key=lambda record:record[0])

    root_cuts=[]
    n=len(points)
    for cut in range(1,n):
        turns=[orientation(i,j,k)*(1 if j<cut else -1)
               for i,j,k in combinations(range(n),3) if i<cut<=k]
        root_cuts.append([turns.count(-1),turns.count(1)])
    return best(0,n),root_cuts


if __name__=='__main__':
    for n in range(3,9):
        for heights in product(range(5),repeat=n):
            points=list(enumerate(heights))
            ret=classify(points)
            if ret and ret[0][0]==1:
                print('points =',points)
                print('minimum, signed tree, disagreeing triples =',ret[0])
                print('(positive-root, negative-root) mixed discrepancies at each cut =',ret[1])
                raise SystemExit
