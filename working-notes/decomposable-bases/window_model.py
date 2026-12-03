"""Globally bounded representation function with prescribed square-root-length windows.

The three example windows have centers 4U, 36U and 324U. A new prime may
be chosen above the whole old set to append stages in the infinite construction.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt

def stage(prime, words):
    assert prime%2 and all(prime%d for d in range(2,isqrt(prime)+1))
    assert all(2*len(word)<prime and all(0<=v<=4 for v in word) for word in words)
    base=5*prime
    tag_unit=20*base*prime
    band_unit=100*tag_unit
    tags=(0,1,4,6)
    points=[]
    centers=[]
    for t,word in enumerate(words):
        low_center=3**(2*t)*band_unit
        high_center=3**(2*t+1)*band_unit
        centers.append(low_center+high_center)
        for j,multiplicity in enumerate(word,1):
            half=(j*pow(2,-1,prime))%prime
            square=(j*j)%prime
            for tag in tags[:multiplicity]:
                along=tag*tag_unit + half + base*square
                points.extend([low_center+along,high_center+j-along])
    assert len(points)==len(set(points))
    return sorted(points),centers

def verify_stage(prime,words):
    points,centers=stage(prime,words)
    r=Counter()
    for a,b in combinations_with_replacement(points,2):
        r[a+b]+=1 if a==b else 2
    assert max(r.values())<=8
    for word,center in zip(words,centers):
        assert [r[center+j] for j in range(1,len(word)+1)]==[2*v for v in word]
    print("p",prime,"points",len(points),"total distinct sums",len(r),
          "maximum ordered count",max(r.values()),"window lengths",list(map(len,words)))

if __name__=="__main__":
    for prime in (23,67):
        length=(prime-1)//2
        words=[[4 if ((j+1)*(k+2)+j//3)%3==0 else 1 for j in range(length)] for k in range(3)]
        verify_stage(prime,words)
    verify_stage(31,[[j%5 for j in range(15)],[4]*15,[1]*15])
