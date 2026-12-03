"""Two different translated decompositions of a row, independently enumerate both pieces."""
from itertools import combinations
tests=cases=0
for m in range(3,13):
    for bits in range(1,1<<m,2):
        C={i for i in range(m) if bits>>i&1}
        rem=set(range(m))-C
        if not rem:continue
        v=min(rem)
        D={r-v for r in rem}
        for u in range(1,m):
            tests+=1
            if {x+u for x in C}|D!=set(range(m)) or len(C)+len(D)!=m:continue
            cases+=1
            assert m%(u+v)==0
            assert C=={j*(u+v)+i for j in range(m//(u+v)) for i in range(v)}
            assert D=={j*(u+v)+i for j in range(m//(u+v)) for i in range(u)}
print('Translated complete rows checked',tests,'two distinct decompositions',cases)
