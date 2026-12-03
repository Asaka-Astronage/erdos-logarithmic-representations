"""Exact primal/dual finite checks for the weighted obstruction family of the last lemma."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from collections import defaultdict,Counter


def families(S,P,t):
    all_edges=set()
    profiles=[]
    for other,self_sum in ((P,False),(S,True)):
        rows=defaultdict(list)
        for a in S:
            for b in other:
                if self_sum and b<a:continue
                rows[a+b].append(frozenset((a,b)) if self_sum else frozenset((a,)))
        for row in rows.values():
            if len(row)<t:continue
            assert sum(map(len,row))==len(set.union(set(),*row))
            profiles.append(row)
            for pieces in combinations(row,t):
                all_edges.add(frozenset().union(*pieces))
    return sorted(all_edges,key=lambda v:tuple(sorted(v))),profiles


def simplex(S,edges,capacity):
    # Maximize sum y_e, A y <= capacity; slacks are a starting feasible basis.
    k=len(edges);n=len(S)
    T=[[F(int(a in edge)) for edge in edges]+[F(i==j) for j in range(n)]+[capacity[i]]
       for i,a in enumerate(S)]
    T.append([-F(1)]*k+[F(0)]*(n+1))
    basic=list(range(k,k+n))
    while True:
        entering=next((i for i,c in enumerate(T[-1][:-1]) if c<0),None)
        if entering is None:break
        cand=[(T[i][-1]/T[i][entering],basic[i],i) for i in range(n) if T[i][entering]>0]
        _,_,leaving=min(cand)
        p=T[leaving][entering]
        T[leaving]=[v/p for v in T[leaving]]
        for i,row in enumerate(T):
            if i==leaving:continue
            coef=row[entering]
            if coef:T[i]=[v-coef*u for v,u in zip(row,T[leaving])]
        basic[leaving]=entering
    y=[F(0)]*k
    for i,b in enumerate(basic):
        if b<k:y[b]=T[i][-1]
    z=T[-1][k:k+n]
    assert all(sum(y[j] for j,e in enumerate(edges) if a in e)<=capacity[i] for i,a in enumerate(S))
    assert all(sum(z[i] for i,a in enumerate(S) if a in e)>=1 for e in edges)
    assert sum(y)==sum(u*v for u,v in zip(z,capacity))==T[-1][-1]
    return z,sum(y)


def main():
    rng=Random(99)
    checks=nonzero=fractional=0;max_ratio=F(0)
    for run in range(96):
        S=sorted(rng.sample(range(2,15),rng.randrange(3,8)))
        P=rng.sample(range(12),rng.randrange(3,9))
        t=2+run%3
        edges,profiles=families(S,P,t)
        weights=[F(1+rng.randrange(4),2+i) for i in range(len(S))]
        z,opt=simplex(S,edges,weights)
        prices=dict(zip(S,z))
        for row in profiles:
            values=sorted(sum(prices[a] for a in e) for e in row)
            best=min(sum(group) for group in combinations(values,t))
            formula=max(t*u-sum(max(0,u-v) for v in values) for u in set(values))
            assert best==formula and best>=1
        removed={a for a in S if prices[a]>=F(1,2*t)}
        assert all(removed&e for e in edges)
        assert sum(weights[i] for i,a in enumerate(S) if a in removed)<=2*t*opt
        remaining=set(S)-removed
        assert max(Counter(a+b for a in remaining for b in P).values(),default=0)<t
        assert max(Counter(a+b for a,b in combinations(sorted(remaining),2)).values(),default=0)<t
        assert max(Counter(a+b for a in remaining for b in remaining).values(),default=0)<=2*t-2
        cover=min(sum(w for w,b in zip(weights,mask) if b) for mask in product(range(2),repeat=len(S))
                  if all(any(mask[i] for i,a in enumerate(S) if a in e) for e in edges))
        assert opt<=cover<=2*t*opt
        if opt:
            nonzero+=1;fractional+=(cover>opt)
            max_ratio=max(max_ratio,cover/opt)
        checks+=1
    print('models',checks,'positive optima',nonzero,'strict integral gaps',fractional,
          'largest integral/fractional ratio',max_ratio)

if __name__=='__main__':main()
