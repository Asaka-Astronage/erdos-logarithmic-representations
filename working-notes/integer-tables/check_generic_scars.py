"""Check the cumulative defect identity and the separation test for multiple scars."""
from collections import Counter
from itertools import combinations
from random import Random
from bisect import bisect_left

def reflected(ds,C):return {C-x:w for x,w in ds.items()}
def hull_defects(P,Q):
    n=len(P)*len(Q)
    assert P[-1]+Q[-1]==n-1
    r=Counter(a+b for a in P for b in Q)
    return {j:r[j]-1 for j in range(n) if r[j]!=1}
def correlations(ds,C):
    r=Counter()
    for x,w in ds.items():
        for y,v in ds.items():r[C+x-y]+=w*v
    return r
def valid_locations(s,C):
    k=len(s); h=k//2; B=8*h*h
    t=sorted(list(s)+[C-x for x in s])
    if t[0]<=B or C-t[-1]<=B or min(y-x for x,y in zip(t,t[1:]))<=2*B+2:return False
    terms=sorted({C+x-y for x in t for y in t})
    for x in t:
        i=bisect_left(terms,x)
        if any(abs(y-x)<=3*B+2 for y in terms[max(0,i-1):i+1]):return False
    u=[min(x,C-x) for x in s]
    l=[d for x,y in combinations(u,2) for d in [abs(x-y),C-x-y]]
    return len(set(l))==len(l)

def audit(P,Q):
    C=P[-1]+Q[-1]
    D=hull_defects(P,Q)
    E=hull_defects(tuple(P[-1]-a for a in P[::-1]),Q)
    assert sum(v*v for v in D.values())==sum(v*v for v in E.values())
    de=correlations(D,C); ee=correlations(E,C)
    W=0
    cost=0
    for j in range(C+1):
        W+=D.get(j,0)+D.get(C-j,0)-E.get(j,0)-E.get(C-j,0)
        assert W==ee[j]-de[j]
        cost+=abs(W)
    if all(abs(v)==1 for v in D.values()):
        h=len(D)//2
        assert cost<=8*h*h
        if h and valid_locations(tuple(D),C):
            assert E==D or E==reflected(D,C)
    return D,E

tested=0
for m in range(3,13):
    for pos in range(1,m-1):
        P=tuple(sorted((set(range(m))-{pos})|{m+pos}))
        c=pos+1
        for j in range(1,m):
            Q=tuple(i*m-c*(i>=j) for i in range(m))
            D,E=audit(P,Q)
            tested+=1
print('ordinary cumulative identities',tested)

for m in (4,5,8,13,21,37):
    P=tuple(sorted((set(range(m))-{2})|{m+2}))
    Q=tuple([i*m for i in range(m-1)]+[(m-1)*m-3])
    D,E=audit(P,Q)
    assert E!=D and E!=reflected(D,m*m-1)
    print('both asymmetric',m,'holes',sorted(x for x,v in D.items() if v<0),'doubles',sorted(x for x,v in D.items() if v>0))

rng=Random(1701)
for m,h in ((101,2),(257,3),(503,4),(997,5)):
    def trial():
        endpoints=sorted(rng.sample(range(1,m-1),2*h))
        # Shift [l,r) in a complete grid by +1. Each endpoint then has a signed unit defect.
        ds={e*m:(-1)**(j+1) for j,e in enumerate(endpoints)}
        return endpoints,ds
    cnt=0
    ex=None
    for _ in range(100):
        ep,D=trial()
        if valid_locations(tuple(D),m*m-1):
            cnt+=1
            if ex is None:ex=ep,D
    if ex:
        ep,D=ex
        # Compute full counts by ordinary interval endpoint differences, no FFT.
        grad=Counter()
        for i in range(m):
            q=i*m+(sum(b<=i for b in ep)%2)
            grad[q]+=1
            grad[q+m]-=1
        pred=Counter({0:1,m*m:-1})
        for x,v in D.items():pred[x]+=v;pred[x+1]-=v
        assert grad==pred
    print('separated factorable profiles',m,'h',h,'out of 100',cnt,'first endpoints',ex[0] if ex else None)
