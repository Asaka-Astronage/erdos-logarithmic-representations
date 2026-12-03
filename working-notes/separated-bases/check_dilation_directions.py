"""Discrete Gram matrices of the approximate lattices for rounded one-scale dilations."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import sqrt
from random import Random

rng=Random(7626)


def differences(l,x,k,c):
    out=set()
    for j in range(1,2*c*x//l+2):
        # Points with absolute displacement strictly below one at the physical scale.
        a=(j*l-1)*x//(x+k)+1
        b=((j*l+1)*x-1)//(x+k)
        out.update(range(max(a,1),min(b,c*x)+1))
    return out


def solve(l):
    x=l*l;c=2
    ks=rng.sample(range(x+1),l)
    ds=[differences(l,x,k,c) for k in ks]
    for i,z in enumerate(ds):
        if i>=2:break
        direct={d for d in range(1,c*x+1) if any(abs((x+ks[i])*d-j*l*x)<x
                       for j in {((x+ks[i])*d)//(l*x),((x+ks[i])*d)//(l*x)+1} if j>=1)}
        assert z==direct
    gram=[[len(a&b) for b in ds] for a in ds]
    off=[sum(r)-r[i] for i,r in enumerate(gram)]
    keep=[i for i,total in enumerate(off) if total*l<=2*sum(off)]
    assert len(keep)*2>=l
    rowmax=max(sum(gram[i][j] for j in keep) for i in keep)
    largest=Fraction(rowmax,l)
    profiles=[]
    for sidon_candidate in (sorted(rng.sample(range(x),l)),[u*l for u in range(l)],
                            [u*l+(u*u%l) for u in range(l)]):
        s=sidon_candidate
        f=Counter(abs(a-b) for a,b in combinations(s,2))
        norm=sum(n*n for n in f.values())
        energy=Counter(a+b for a in s for b in s)
        assert 2*norm+len(s)**2==sum(n*n for n in energy.values())
        lhs=0;quad=[]
        for i in keep:
            r=sum(f[d] for d in ds[i]);lhs+=r*r
            bins=Counter((a*(x+ks[i])//x)%l for a in s)
            count=sum(n*(n-1)//2 for n in bins.values())
            assert count<=r
            quad.append(count)
        assert lhs<=rowmax*norm
        profiles.append((max(energy.values()),max(quad),round(lhs/(rowmax*norm),4)))
    print('L',l,'directions',len(ks),'kept',len(keep),'Gram bound',str(largest),
          'self peak, max collisions, Bessel ratio',profiles)


if __name__=='__main__':
    for l in (7,13,21,33,49,67):
        solve(l)
