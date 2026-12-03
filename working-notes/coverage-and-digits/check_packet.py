"""Construct small cyclic inputs, enumerate lifted sums and reconstruct labels in digit order."""
from collections import Counter
from itertools import combinations,permutations
from math import prod
from random import Random
import json

def greedy(B,rng):
    m=B*B
    # Start from a small random prefix that covers; then remove individually redundant points.
    order=list(range(m));rng.shuffle(order)
    s=[]; cover=[0]*m
    for x in order:
        for y in s: cover[(x+y)%m]+=2
        cover[2*x%m]+=1;s.append(x)
        if min(cover):break
    rng.shuffle(s)
    for x in s[:]:
        if cover[2*x%m]>1 and all(cover[(x+y)%m]>2 for y in s if y!=x):
            for y in s:
                cover[(x+y)%m]-=1 if x==y else 2
            s.remove(x)
    return sorted(s)

def packet(B,rng):
    V=greedy(B,rng);U=greedy(B,rng)
    labels=U[:];rng.shuffle(labels)
    raw={c+B**2*(v+s) for s,c in enumerate(labels) for v in V}
    return U,V,labels,raw

def audit(B,pack):
    U,V,labels,raw=pack; m=B*B;N=m*m
    mu=Counter((x+y)%m for x in U for y in U)
    mv=Counter((x+y)%m for x in V for y in V)
    base=sorted({x%N for x in raw})
    rs=Counter((x+y)%N for x in base for y in base)
    assert len(rs)==N and max(rs.values())<=max(mu.values())*max(mv.values())
    win=max(sum(h-len(labels)<v<=h for v in V) for h in range(m+len(labels)))
    assert max(Counter(x//m for x in raw).values())<=win
    # At the first B-digit freeze the register B*y-v. The next digit adds z.
    rec={h*m+labels[rank] for y in range(B+2+len(labels)//B)
         for v in V if -B< B*y-v<len(labels)
         for z in range(B) if 0<=(rank:=B*y-v+z)<len(labels)
         for h in [B*y+z]}
    assert rec==raw
    print(json.dumps(dict(B=B,low=len(U),high=len(V),raw=len(raw),peak=max(rs.values()),row_bound=win,holes=N-len(rs))),flush=True)

def audit_pair(B,D,small,big):
    U,V,lab,A=small;U1,V1,lab1,A1=big
    d=D//B;m=B*B;M=D*D
    s0={c:s for s,c in enumerate(lab)};s1={c:s for s,c in enumerate(lab1)}
    actual=Counter(a+b for a in A for b in A1)
    rng=Random(B)
    targets=[*rng.sample(list(actual),min(128,len(actual))),max(actual,key=actual.get)]
    L0=max(Counter(x+y for x in U for y in U1).values())
    comp={r:{(v-r)//(d*d) for v in V if v%(d*d)==r} for r in range(d*d)}
    L1=max((max(Counter(x+y for x in P for y in V1).values(),default=0) for P in comp.values()),default=0)
    total=0
    for n in targets:
        eligible=[(c1,(n-c1)%m) for c1 in U1 if (n-c1)%m in s0]
        assert len(eligible)<=(d*d+1)*L0
        predicted=0;expectation=0
        for c1,c in eligible:
            z=(n-c1-c)//m-s0[c]
            r=z%(d*d);P=comp[r]
            H=(z-r)//(d*d)
            one=sum(H-x-s1[c1] in V1 for x in P)
            assert one<=L1
            predicted+=one
            expectation+=sum(sum(0<=H-x-y<len(lab1) for y in V1) for x in P)/len(lab1)
        assert actual[n]==predicted
        total+=predicted
    print(json.dumps(dict(pair=[B,D],low_peak=L0,compressed_peak=L1,raw_max=max(actual.values()),
            targets_checked=len(targets),representations_checked=total)),flush=True)

def permutation_weights():
    # Ordered distinct products for arbitrary [0,1] tables and the exact counting factor.
    rng=Random(2026)
    for N in range(3,8):
        W=[[rng.randrange(5) for _ in range(N)] for _ in range(N)]
        for k in range(1,4):
            inc=0
            for pi in permutations(range(N)):
                inc+=sum(prod(W[i][pi[i]] for i in g) for g in combinations(range(N),k))
            from math import factorial
            inc/=factorial(N)
            mu=sum(map(sum,W))/N
            assert inc<=N**k*mu**k/(prod(N-i for i in range(k))*factorial(k))+1e-7
    print(json.dumps({'permutation_moment_checks':15}),flush=True)

if __name__=='__main__':
    rng=Random(41)
    packs={B:packet(B,rng) for B in (3,4,6,8,12,16)}
    for B,p in packs.items():audit(B,p)
    for B,D in ((3,6),(4,8),(6,12),(8,16),(4,16)):
        audit_pair(B,D,packs[B],packs[D])
    permutation_weights()
