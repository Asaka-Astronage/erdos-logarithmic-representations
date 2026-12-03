"""Exact first moments for mixed cyclic lifts and equality examples for every multiplicity."""
import itertools,json,random
from collections import Counter
def table(f,g,d):
    b=len(f)
    out=[[0]*b for _ in range(b)]
    for x,fx in enumerate(f):
        for y,gy in enumerate(g):
            carry,h=divmod(x+y+d,b)
            out[h][(fx+gy+carry)%b]+=1
    return out
def verify(pairs,b):
    C=sum(sum(f)+sum(g)+b-1+d for f,g,d in pairs);m=len(pairs)
    mat=[[0]*b for _ in range(b)]
    for f,g,d in pairs:
        T=table(f,g,d)
        for h in range(b):
            for z,a in enumerate(T[h]):mat[h][z]+=a
    forced=0
    for h,row in enumerate(mat):
        assert sum(row)==m*b
        assert (sum(z*c for z,c in enumerate(row))-C+m*h)%b==0
        if (C-m*h-m*b*(b-1)//2)%b:
            assert min(row)<m<max(row);forced+=1
    return mat,forced
def exhaustive(b):
    F=list(itertools.product(range(b),repeat=b));tested=0;mins=[b*b]*2
    for f in F:
        for g in F:
            for d in (0,1):
                T,_=verify([(f,g,d)],b);tested+=1
                mins[d]=min(mins[d],sum(not v for row in T for v in row))
    return dict(case='all_graph_pairs',b=b,tests=tested,min_missing=mins)
def interval(b,m):
    pairs=[]
    for a in range(m):
        f=[a*x%b for x in range(b)]
        g=[((a+1)*y+a)%b for y in range(b)]
        pairs.append((f,g,0))
    T,bad=verify(pairs,b)
    for h,row in enumerate(T):assert all(v==m+int(z==0)-int(z==m*(h+1)%b) for z,v in enumerate(row))
    return dict(case='telescoping',b=b,m=m,nonconstant_horizontal=bad,too_few=sum(v<m for r in T for v in r),too_many=sum(v>m for r in T for v in r))
if __name__=='__main__':
    for b in (2,3):print(json.dumps(exhaustive(b),separators=(',',':')))
    for b in (3,4,5,7,8,11,12,17):
        for m in sorted(set([1,2,3,b//2,b-1,b])):print(json.dumps(interval(b,m),separators=(',',':')))
    rng=random.Random(74813)
    for b in (4,6,7,13):
        trials=0
        for m in range(1,8):
            for _ in range(30):
                pairs=[([rng.randrange(b) for x in range(b)],[rng.randrange(b) for x in range(b)],rng.randrange(2)) for i in range(m)]
                verify(pairs,b);trials+=1
        print(json.dumps(dict(case='arbitrary_parent_graphs',b=b,tests=trials),separators=(',',':')))
