"""Exact overlapping-pair insertion bounds under upper caps, and distinct hole moments."""
from fractions import Fraction
from itertools import combinations,permutations
from math import prod
from random import Random


def inspect(n,rng):
    ps=[Fraction(rng.choice((1,2,3)),20) for _ in range(n)]
    totals=list(range(3,2*n-3))
    trials={s:[(1<<a)|(1<<(s-a)) for a in range(n) if a<s-a<n] for s in totals}
    caps={s:rng.choice((1,1,2)) for s in totals}
    def allowed(mask):
        return all(sum(not pair & ~mask for pair in trials[s])<=caps[s] for s in totals)
    good=[allowed(mask) for mask in range(1<<n)]
    prob=[prod(p if mask>>a&1 else 1-p for a,p in enumerate(ps)) for mask in range(1<<n)]
    selected=rng.sample(totals,3)
    pool=[pair for s in selected for pair in trials[s]]
    rng.shuffle(pool)
    prior=[];checks=0;overlap=0
    for pair in pool:
        inds=[i for i in range(n) if pair>>i&1]
        before=[mask for mask,w in enumerate(prob) if good[mask] and all(q & ~mask for q in prior)]
        mass=sum(prob[m] for m in before)
        hit=sum(prob[m] for m in before if not pair & ~m)
        danger=sum(w for m,w in enumerate(prob) if not good[m|pair])
        other={j for p in prior if p&pair for j in range(n) if p & ~pair & (1<<j)}
        extra=sum((ps[j] for j in other),Fraction(0))
        assert len(other)<=2*(len(selected)-1)
        assert hit >= mass*prod(ps[i] for i in inds)*(1-danger-extra)
        checks+=1;overlap+=bool(other);prior.append(pair)
    w=[Fraction(rng.randint(1,4),16) for s in selected]
    for mask in range(1<<len(w)):
        z=sum((v for i,v in enumerate(w) if mask>>i&1),Fraction(0))
        for s in (2,3):
            dist=sum(prod(w[i] for i in ids) for ids in permutations(range(len(w)),s) if all(mask>>i&1 for i in ids))
            assert dist>=max(0,z-(s-1)*max(w))**s
    return checks,overlap


if __name__=='__main__':
    rng=Random(211)
    counts=[0,0]
    for n in range(6,10):
        for _ in range(10):
            for i,k in enumerate(inspect(n,rng)):counts[i]+=k
    print('Cap-conditioned insertions, including a shared endpoint with earlier trials:',*counts)
    print('Distinct weighted factorial moments: 640 exact subset/order checks')
