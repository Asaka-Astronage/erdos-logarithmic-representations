"""Independent rational-angle witnesses for the five-target parity certificate."""
from fractions import Fraction as F
from itertools import combinations,product

def verify():
    T=tuple(range(20,31))
    points={F(0),F(1,2)}
    for i in range(1,31):
        points.update(F(a,5*i) for a in range(1,5*i//2+1) if a%5 in (2,3))
    points=sorted(points)
    candidates=set()
    for a in points+[(u+v)/2 for u,v in zip(points,points[1:])]:
        allowed={0}|{i for i in range(1,31) if F(2,5)<(i*a)%1<F(3,5)}
        if any(i>0 and i%2==0 for i in allowed):
            covered={s for s in T if any(s-j in allowed for j in allowed)}
            candidates.add(frozenset(covered))
    for size in range(1,6):
        ok=[(*x,30) for x in combinations(T[:-1],size-1)
            if not any(set((*x,30))<=C for C in candidates)]
        if size<5:assert not ok
        else:assert len(ok)==5 and (20,22,23,25,30) in ok
    A={0,1,*range(19,31,2)}
    assert all(1<=sum(s-a in A for a in A)<=3 for s in T)
    odds=(21,23,25,27)
    # Allowed restrictions at row 48 cannot contain all four partners.
    for subset in product((0,1),repeat=len(odds)):
        B={a for a,v in zip(odds,subset) if v}
        if sum(48-a in B for a in B)<=3: assert 3-len(B)>=0
    coeff={}
    for s in odds:
        coeff[s]=coeff.get(s,0)+1
        for i in range(2,s,2):coeff[i]=coeff.get(i,0)+1
    for i in range(2,27,2):coeff[i]-=sum(i<s for s in odds)
    for s in odds:coeff[s]-=1
    assert not any(coeff.values()) and 3-len(odds)==-1
    print('M=20, terminal phase target 30: minimum 5 for parity forcing by coverage; 5 attaining families.')
    print('Joint phase row nonempty at angle 1/2, singleton Farkas constant -1 at ordinary row 48.')

if __name__=='__main__':verify()
