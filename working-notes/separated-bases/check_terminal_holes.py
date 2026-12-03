"""Check conversion of terminal holes into a consecutive block of good earlier levels."""
from bisect import bisect_right
from math import log
from random import Random

rng=Random(20261130)
counts=blocks=nontrivial=0
for base in (2,3,4):
    limit=2500
    levels=[1]
    while levels[-1]<limit:
        levels.append(levels[-1]*base)
    for mode in range(7):
        if base==4:
            s={0}
            while max(s,default=0)<limit//4:
                nxt=4**(max((a.bit_length()+1)//2 for a in s) if len(s)>1 else 0)
                s|={a+nxt for a in s}
            raw=sorted({a for a in s|{2*x for x in s} if a<=limit})
        else:
            raw=sorted({0,1,*[min(limit,int((j/rng.uniform(.9,1.15))**2/3)) for j in range(1,105)]})
        kept=[a for a in raw if mode==0 or rng.randrange(10)>=mode]
        covered={a+b for a in kept for b in kept if a+b<=limit}
        hs=[0]
        for n in range(1,limit+1):hs.append(hs[-1]+int(n not in covered))
        for x in range(4,limit+1):
            h=hs[x];lo=4*(1+h)
            inspected=[q for q in levels if lo<=q<=x]
            assert all(4*hs[q-1]<=q for q in inspected)
            bound=log(max(1,x/lo))/log(base)-1
            assert len(inspected)>=bound-1e-12
            counts+=1;blocks+=len(inspected);nontrivial+=bool(inspected)
print('terminal scales',counts,'certified good stages in blocks',blocks,'nonempty blocks',nontrivial)
