"""Construct and recount local witnesses crossing the middle and ends of both constraints."""
from collections import Counter
from itertools import combinations
from random import Random
from check import make, sidon, prime_after
from bands import PARAMS

def verify_demands():
    rng = Random(608)
    m,H,N,B,g,p,W = 4,12,20,6,3,11,34
    L,Y,hh,_ = make(m,H,N,B,g,p,W)
    trials = retries = 0
    for j in range(100):
        # Plant up to two compatible tail pairs; all other requests are free.
        u,v,w,z = rng.sample(range(4),4)
        tail = {L-(1+t+4*rng.randrange(3)) for t in (u,v,w,z)}
        a,b,c,d = sorted(tail)
        S = {a+b,c+d,2*L-1-rng.randrange(B),L+j,2*L-L//500-j}
        S.update(rng.randrange(L,2*L-L//100) for _ in range(3))
        X = tail | {n-(2*L-B) for n in S if n>=2*L-B}
        def valid(low):
            mixed = Counter(x+y for x in low for y in Y if 2*L<=x+y<4*L)
            return all(hh[n]+num<=4 for n,num in mixed.items())
        assert valid(X)
        for s in sorted(S):
            if any(s-x in Y or (s-x!=x and s-x in X) for x in X):
                continue
            for attempt in range(100):
                x = rng.randrange(s-L+1,(s-1)//2+1)
                candidate = X | {x,s-x}
                if valid(candidate):
                    X = candidate
                    retries += attempt
                    break
            else:
                raise AssertionError((j,s))
        pairs = Counter(x+y for x in X for y in Y)
        pairs.update(a+b for a,b in combinations(X,2))
        assert all(hh[n]+v<=4 for n,v in pairs.items() if 2*L<=n<4*L)
        assert all(pairs[n]+hh[n]>=1 for n in S)
        trials += len(S)
    print('mixed-location experiments, total first-window requests, additional draws:',100,trials,retries)

def verify_dense_part():
    for g,p in [(2,13),(3,31),(5,61),(9,89)]:
        R=10*p*p
        L=10000*g*g*R
        q=prime_after(2*g)
        centers=[PARAMS[1]*g*g*R+R*sidon(i,q)+(PARAMS[3]*g*g*R if i>=g else 0)
                 for i in range(2*g)]
        Z=[c+sidon(j,p) for c in centers for j in range(p)]
        sums=Counter(a+b for a,b in combinations(Z,2))
        diffs=Counter(b-a for a,b in combinations(sorted(Z),2))
        center_diffs={b-a for a,b in combinations(sorted(centers),2)}
        assert max(sums.values())<=2
        assert all(cnt<=4*g*g+(p if d in center_diffs else 0) for d,cnt in diffs.items())
        left=sum(L<=y and 4*y<5*L for y in Z)
        assert 100000*left**2==L
        print('undilated g,p,L,left,max U,max positive difference',g,p,L,left,max(sums.values()),max(diffs.values()))

if __name__=='__main__':
    verify_demands()
    verify_dense_part()
