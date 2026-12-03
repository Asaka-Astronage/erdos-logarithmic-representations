"""Small exact checks of the two incident physical blocks and the additive path cost."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
from math import isqrt
from random import Random
import sys
sys.dont_write_bytecode=True
from check_weighted_packing import simplex

def pairs(A):
    rows=defaultdict(list)
    for a,b in combinations_with_replacement(sorted(A),2):
        rows[a+b].append((a,b))
    return rows

def strong(rows,n):
    return [(a,b) for a,b in rows.get(n,[]) if a>isqrt(n)]

def checks():
    rng=Random(969111)
    early=overflow=positive=roundings=coincident=restricted=0
    for trial in range(48):
        layers=[[2,3],sorted(rng.sample(range(4,16),6)),
                sorted(rng.sample(range(16,50),8))]
        A=[0,1]+sum(layers,[])
        allrows=pairs(A)
        t=2+trial%2; erase=set(); cost=F(0); missing=set();L=50
        for j,start,end in [(1,4,16),(2,16,L)]:
            U=layers[j-1]+layers[j];rows=pairs(U)
            edges=set()
            for n in range(start,end):
                r=strong(rows,n)
                assert r==strong(allrows,n)
                restricted+=1
                if not r: missing.add(n)
                if not r and allrows.get(n):early+=1
                for e in combinations(r,t):
                    edges.add(frozenset(v for ab in e for v in ab))
            overflow+=len(edges)
            if not edges:continue
            z,w=simplex(U,sorted(edges,key=sorted),[F(1,1+isqrt(a)) for a in U])
            positive+=1
            d={a for a,v in zip(U,z) if v>=F(1,2*t)}
            coincident+=len(d&erase)
            erase|=d;cost+=2*t*w;roundings+=len(d)
        survivor=pairs(set(A)-erase)
        assert all(len(strong(survivor,n))<t for n in range(4,L))
        assert sum((F(1,1+isqrt(a)) for a in erase),F())<=cost
        # For an exact weighted loss inequality one can use any nonnegative target weights.
        # Compute the whole partner kernel, including both sides of the current interface.
        W=lambda n:F(1,1+n)
        lost={n for n in range(4,L) if n not in missing and not survivor.get(n)}
        assert sum(map(W,lost),F())<=sum((W(a+b) for a in erase for b in A if 4<=a+b<L),F())
    print('square blocks and cutoff, exact target fibers',restricted,'targets covered by small input only',early)
    print('distinct overload edges summed over models',overflow,'positive LPs',positive,
          'local marks',roundings,'marks shared by two interfaces',coincident)
    # Min-plus composition across actual disjoint-block tables, including the absent-target cost.
    # Endpoint cap choices are finite samples, so path costs can also be checked by full enumeration.
    menus=[[(2,3),(2,),(3,)],[(4,5,6,7,11),(4,6,8,12),(5,7,9,14)],
           [(16,18,22,29,39),(17,19,23,34,38),(16,21,25,29,35),(16,18,24,32,40)]]
    def edge(a,b,lo,hi,t):
        U=sorted(a+b);rows=pairs(U);edges=set();holes=F(0)
        for n in range(lo,hi):
            r=strong(rows,n)
            if not r:holes+=F(1,n+1)
            for group in combinations(r,t):
                edges.add(frozenset(x for ab in group for x in ab))
        _,cost=simplex(U,sorted(edges,key=sorted),[F(1,1+isqrt(x)) for x in U])
        return holes+2*t*cost
    for t in (2,3):
        a=[[edge(x,y,4,16,t) for y in menus[1]] for x in menus[0]]
        b=[[edge(y,z,16,50,t) for z in menus[2]] for y in menus[1]]
        dp=[min(a[x][y] for x in range(3)) for y in range(3)]
        complete=[min(dp[y]+b[y][z] for y in range(3)) for z in range(4)]
        for z in range(4):
            assert complete[z]==min(a[x][y]+b[y][z] for x,y in product(range(3),repeat=2))
        print('actual menu size 3x3x4, t',t,'minimum weighted path cost',str(min(complete)),float(min(complete)))
    for p in (3,5,7,11,17,31):
        N=(16*p)**2; step=isqrt(N)*2
        A=[2*step+i*step+(i*i%p) for i in range(p)];B=[N-a for a in A]
        H=max(A)
        assert min(A)>isqrt(N) and H<N//2
        assert min(y-x for x,y in zip(A,A[1:]))>=isqrt(N)
        def peak(a):return max(Counter(x+y for x in a for y in a).values())
        assert peak(A)==peak(B)==2 and sum(N-a in B for a in A)==p
        print('sharp cutoff example n,H,ordered self peaks,mixed at n',N,H,2,p)
if __name__=='__main__':checks()
