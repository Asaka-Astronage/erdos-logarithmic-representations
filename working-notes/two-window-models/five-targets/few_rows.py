"""Construct one low set covering the entire first window while testing specified second rows."""
from collections import Counter
from itertools import combinations
from math import isqrt
from random import Random


def check(L,Y,T,seed,w0=32):
    rng=Random(seed)
    F={L-n+y for n in T for y in Y if 1<=L-n+y<=L}
    small=next((y for y in Y if 4*y<5*L and
                all(sum(n-2*L+t+y in Y for t in range(1,w0))<=1 for n in T)),None)
    if small is None:
        return None
    X={2*L-t-small for t in range(1,w0)}
    w=w0
    while w<=L:
        q=max(1,isqrt(w)//5)
        deficits=set()
        for _ in range(3):
            shift=rng.randrange(w//16+1)
            deficits.update(w//4+(q+1)*j+shift for j in range(q))
            deficits.update(a-shift for a in range(q*((w//2+q-1)//q),2*w+1,q))
        X.update(L-u for u in deficits-F if 1<=u<=L)
        w*=2
    assert all(0<=x<L for x in X)
    # Bit-set representation of the unrestricted integer interval, with strict low-low sums.
    sums=0
    upper=sum(1<<y for y in Y)
    for x in sorted(X,reverse=True):
        sums |= upper<<x
        upper |= 1<<x
    hits=((sums>>L)&((1<<L)-1)).bit_count()
    counts=[sum(n-x in Y for x in X) for n in T]
    assert max(counts,default=0)<=1
    return hits,len(X),sum(counts),sum(x+d in X for x in X for d in (1,2))


def main():
    for p in (11,19,31,53):
        L=40*p*p
        B={L+4*p*i+i*i%p for i in range(p)}
        shift=L//2
        Y=B|{y+shift for y in B}
        high=Counter(a+b for a,b in combinations(Y,2))
        assert max(high.values())==2
        double=sorted(n for n,u in high.items() if 2*L<=n<4*L and u==2)
        # Test two actual double rows plus a row aligned with a large moving difference at the edge.
        T={double[0],double[len(double)//2],2*L-1+shift}
        out=[check(L,Y,T,s) for s in range(12)]
        ok=[v for v in out if v and v[0]==L]
        assert ok
        print('L',L,'left',p,'rows',sorted((n,high[n]) for n in T),
              'full coverage trials',len(ok),'/ 12','first success (covered, size, mixed total, B2)',ok[0])
if __name__=='__main__':
    main()
