"""Check local Sidon energies and reflected spikes in ordinary integer layer pairs."""
from collections import Counter
from math import isqrt


def pair_counts(a,b):
    return Counter(x+y for x in a for y in b)


def energy(c):
    return sum(v*v for v in c.values())


pieces=[]
for k,p in enumerate((7,23,83,331),start=2):
    T=16**k
    low={x+p*((x*x)%p) for x in range(p//2+1)}
    left={2*T//5+z for z in low};right={2*T-z for z in left}
    pieces.extend((left,right))
    allpoints=set.union(*pieces)
    assert len(allpoints)==sum(map(len,pieces))
    ee=[energy(pair_counts(S,S)) for S in pieces]
    assert ee==[2*len(S)**2-len(S) for S in pieces]
    for i,S in enumerate(pieces):
        for j,B in enumerate(pieces[:i+1]):
            assert energy(pair_counts(S,B))**2 <= ee[i]*ee[j]
    total=pair_counts(allpoints,allpoints)
    E=energy(total)
    assert total[2*T]>=2*len(low)
    assert E <= 2*sum(isqrt(len(S)-1)+1 for S in pieces)**4
    print('k, points, energy, fixed sum, ordered peak there, squared contribution',k,len(allpoints),E,2*T,total[2*T],total[2*T]**2)
