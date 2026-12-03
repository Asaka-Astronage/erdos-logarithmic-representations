"""Check the minimal parent, quotient carries, and the sum of positive-side excesses."""
from bisect import bisect_left
from collections import Counter,defaultdict
from itertools import product
from math import isqrt
from random import Random


def ordered(points,modulus):
    out=Counter((a+b)%modulus for a in points for b in points)
    return [out[h] for h in range(modulus)]


def trees():
    rng=Random(20261130); checked=plateaus=0
    for _ in range(96):
        levels=[(3,sorted(rng.sample(range(3),rng.randrange(1,4))))]
        for b in (2,3,2):
            q,S=levels[-1]; child=b*b
            out=[a+q*d for a in S for d in rng.sample(range(child),b)]
            rr=ordered(out,q*child); parent=ordered(S,q)
            for h in range(q):
                assert sum(rr[h::q])==child*parent[h]
                if min(rr[h::q])==parent[h]:
                    assert len(set(rr[h::q]))==1
                    if parent[h]>0:plateaus+=1
            levels.append((q*child,out))
            checked+=q
        for i,(q,S) in enumerate(levels[:-1]):
            for Q,E in levels[i+1:]:
                L=Q//q
                rows=defaultdict(list)
                for a in E:rows[a%q].append(a//q)
                totals=[0]*Q
                for u,v in product(S,repeat=2):
                    h=(u+v)%q; carry=(u+v)//q
                    for x in rows[u]:
                        for y in rows[v]:totals[h+q*((x+y+carry)%L)]+=1
                assert totals==ordered(E,Q)
    print('random parent classes',checked,'positive constant refinements',plateaus)


def cumulative(A,B,t):
    return sum(bisect_left(B,t-a) for a in A)


def arc(A,B,N,s):
    # Number in [0,s) minus number in [-s,0), on the circle.
    F=lambda x:cumulative(A,B,x)
    return F(s)+(F(N+s)-F(N))-(F(N)-F(N-s))-(F(2*N)-F(2*N-s))


def test_arcs():
    for N in (4096,16384,65536,262144):
        seq=[x*x for x in range(isqrt(N-1)+1)]
        channels=[(seq[::2],seq[1::3]),(seq[1::2],seq[::3]),(seq[::3],seq[2::3])]
        original=[0]*N
        for A,B in channels:
            for a in A:
                for b in B:original[(a+b)%N]+=1
        tests=[]
        for j in range(2,9):
            s=N>>j
            a=sum(arc(A,B,N,s) for A,B in channels)
            assert a==sum(original[:s])-sum(original[-s:])
            tests.append((a,s))
        print('square channels',N,'differences',tests)
    # Exact flat cyclic channels for which an input concentrates in short windows.
    for m in (3,9,27,81):
        N=m*m; U=list(range(m))
        pair=sorted([x for j in range(m) for x in (j*m,j*m+1)])
        rng=Random(m);rng.shuffle(pair)
        V,W=sorted(pair[:m]),sorted(pair[m:])
        assert Counter((u+v)%N for u in U for v in V+W)=={z:2 for z in range(N)}
        assert all(arc(U,V,N,s)+arc(U,W,N,s)==0 for s in (1,2,max(1,m//2),m))
        print('two exact channels',N,'input sqrt-window near m/2',sum(m//2<=x<m//2+isqrt(m//2) for x in U))
    U=[0,1,2];V=[0,1,3];W=[4,6,7]
    assert Counter((u+v)%9 for u in U for v in V+W)=={z:2 for z in range(9)}
    print('third-session non-coset example at 9 checked')


if __name__=='__main__':trees();test_arcs()
