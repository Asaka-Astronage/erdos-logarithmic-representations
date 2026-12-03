"""Enumerate exact phase cells and branch on an uncovered ordinary sum."""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt

def cells(n):
    changes={}
    for i in range(1,n+1):
        for j in range(i//2+1):
            for edge,enter in ((2,True),(3,False)):
                angle=F(5*j+edge,5*i)
                if angle<F(1,2): changes.setdefault(angle,[]).append((i,enter))
    points={0}
    for left in sorted({F(0)}|changes.keys()):
        for i,on in changes.get(left,[]):
            if on: points.add(i)
            else: points.remove(i)
        yield tuple(sorted(points))

def atom_exists(sums,cap,available):
    pairs={s:[] for s in sums}
    for a,b in combinations_with_replacement(available,2):
        if a+b in pairs:
            pairs[a+b].append((1<<a|1<<b,1 if a==b else 2))
    if any(not ps for ps in pairs.values()): return False
    start=1
    for ps in pairs.values():
        if len(ps)==1: start |= ps[0][0]
    @lru_cache(None)
    def branch(mask):
        missing=None
        for edges in pairs.values():
            count=sum(w for bits,w in edges if bits&mask==bits)
            if count>cap: return False
            if count==0 and (missing is None or len(edges)<len(missing)): missing=edges
        return missing is None or any(branch(mask|bits) for bits,_ in missing)
    return branch(start)

def parity_cells(q,eta,point):
    if q==1: pieces=[(-F(1,5),F(1,5)),(F(2,5),F(3,5))]
    elif q==2: pieces=[(-F(1,10),F(1,10))]
    elif q==3: pieces=[(F(2,15),F(1,5))]
    elif q==5: pieces=[(F(0),F(0))]
    else: pieces=[]
    v=point%F(1,q)
    return any(a-eta<=v+F(k,q)<=b+eta for a,b in pieces for k in (-1,0,1))

def verify():
    for q in range(1,7):
        for e in [F(0),F(1,1000),F(1,200),F(1,100)]:
            boundaries=sorted({F(0),F(1)}|{(v+sign*e-F(i,q))%1 for i in range(q)
                               for v in [F(k,5) for k in range(1,5)] for sign in (-1,1)})
            for x in boundaries+[(a+b)/2 for a,b in zip(boundaries,boundaries[1:])]:
                v=[min(z%1,1-z%1) for z in (x+F(i,q) for i in range(q))]
                assert all(t<=F(1,5)+e or t>=F(2,5)-e for t in v)==parity_cells(q,e,x)
    print('Thickened rational phase intervals: endpoints and interiors for q=1,...,6, four widths.')
    for M in (30,31,42,43):
        for K in (2,3,4):
            low=M-(1-M%2)
            end=2*low+2*(K-2)
            A={0,1,*range(low,end,2)}
            counts=Counter(a+b for a in A for b in A)
            assert all(1<=counts[s]<=K for s in range(M,end))
            assert all(i%2 for i in A if i)
            total=0
            for available in cells(end):
                assert not atom_exists(range(M,end+1),K,available),(M,K,end,available)
                total+=1
            print('Full phase row: M',M,'K',K,'first empty',end,'verified open cells',total)
    # Check the sparse lower bound's constructive mechanism with widely varying sums.
    M=20007
    S=[M,M+1,M+5,M+12,2*M+2,2*M+4]
    A={0,*[s for s in S if s%2]}
    for s in S:
        if any(s-a in A for a in A): continue
        for i in range(1,(s+1)//2,2):
            j=s-i
            if i==j or i in A or j in A: continue
            fresh={(a+x) for a in (i,j) for x in A}|{2*i,2*j}
            if fresh.isdisjoint(S):
                A.update((i,j));break
        else: raise ArithmeticError
    assert max(sum(s-a in A for a in A) for s in S)<=4
    assert min(sum(s-a in A for a in A) for s in S)>=1
    print('Sparse control:',S,'positive odd support',sorted(A-{0}))
if __name__=='__main__':verify()
