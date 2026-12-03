"""Golomb's finite field directions as an abstract control for the correlation test."""
from itertools import permutations
from math import isqrt

def test(m,poly):
    Q=(1<<m)-1
    powers=[]
    x=1
    for _ in range(Q):
        powers.append(x)
        x<<=1
        if x>Q:
            x^=poly
    assert x==1 and len(set(powers))==Q
    logs={x:i for i,x in enumerate(powers)}
    signs=[1-2*(x&1) for x in powers]
    dirs=[(Q+u,3*Q+logs[1^powers[u]]) for u in range(1,Q)]
    assert all(len({f(d,h) for d,h in dirs})==len(dirs)
               for f in (lambda d,h:d,lambda d,h:h,lambda d,h:(h-d)%Q))
    vectors={((a-c)%Q,(b-d)%Q) for (a,b),(c,d) in permutations(dirs,2)}
    assert len(vectors)==len(dirs)*(len(dirs)-1)
    assert all(sum(x*signs[(i+h)%Q] for i,x in enumerate(signs))==-1
               for h in range(1,Q))
    # With the first function supported on one period, these are all nonzero summands.
    assert all(signs[i]*signs[(i+d)%Q]*signs[(i+h)%Q]==1
               for d,h in dirs for i in range(Q))
    q=next(q for q in range(160*Q+1,320*Q) if all(q%j for j in range(2,isqrt(q)+1)))
    ts=set()
    f1=set()
    f2=set()
    for d,h in dirs:
        t=next((s for s in range(10*Q,11*Q)
                if s not in ts and s+d not in f1 and s+h not in f2),None)
        if t is not None:
            ts.add(t)
            f1.add(t+d)
            f2.add(t+h)
    assert len(ts)>=Q//3
    print('Q',Q,'prime',q,'distinct moves/gaps',len(dirs),'difference vectors',
          len(vectors),'disjoint records',len(ts),'test average',f'{Q}/{q}')

if __name__=='__main__':
    for m,poly in ((3,0b1011),(5,0b100101),(7,0b10000011)):
        test(m,poly)
