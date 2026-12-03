"""Separated periodic output slots that route every pair of input slot colors."""
from bisect import bisect_left
from collections import Counter
from itertools import combinations_with_replacement,product
from random import Random

rng=Random(61931)


def rotate(bits,shift,m):
    return ((bits<<shift)|(bits>>(m-shift))) & ((1<<m)-1)


def mask(m,colors):
    order=list(range(m));rng.shuffle(order)
    slots=[-1]*m;rings=[set() for _ in range(colors)]
    for x in order:
        if slots[(x-1)%m]<0 and slots[(x+1)%m]<0:
            c=rng.randrange(colors);slots[x]=c;rings[c].add(x)
    full=(1<<m)-1;digits=[sum(1<<i for i in r) for r in rings]
    for i in range(colors):
        for j in range(i,colors):
            hit=0
            for u in rings[i]:
                hit|=rotate(digits[j],u,m)
            if hit!=full:return None
    assert all(slots[(s+1)%m]<0 for r in rings for s in r)
    return rings


def experiment(m,rings):
    d=len(rings)//2
    g=7;L=(2*m+2)*g
    rows=[]
    for h in range(2):
        pts=sorted(3*L+(3*j)*L+rng.randrange(L//8) for j in range(7) for k in range(d))
        assert len(pts)==len(set(pts))
        assert all(pts[i+d]-pts[i]>L for i in range(len(pts)-d))
        rows.append(pts)
    indexed={};owners={};witnesses=0
    for h in range(2):
        for i,a in enumerate(rows[h]):
            col=d*h+i%d;box=a//g
            z=[n for n in range(-m,m+1) if (box+n)%m in rings[col]]
            assert z
            indexed[h,a]=set(z)
            for n in z:
                b=a+n*g
                assert b not in owners
                owners[b]=(h,a)
    s=sorted(owners)
    assert all(y-x>=g for x,y in zip(s,s[1:]))
    for h,H in combinations_with_replacement(range(2),2):
        lifts=set()
        for a,b in product(rows[h],rows[H]):
            shifts=indexed[h,a]&{-v for v in indexed[H,b]}
            assert shifts
            k=min(shifts,key=abs)
            x,y=a+k*g,b-k*g
            assert x+y==a+b and owners[x]==(h,a) and owners[y]==(H,b)
            assert (x,y) not in lifts
            lifts.add((x,y));witnesses+=1
    return len(owners),witnesses,min(y-x for x,y in zip(s,s[1:]))


for colors,m in [(2,241),(4,1301),(6,3631)]:
    for attempt in range(100):
        rings=mask(m,colors)
        if rings:break
    assert rings
    num,pairs,gap=experiment(m,rings)
    print('labels',colors,'period',m,'attempts',attempt+1,'slot counts',[len(r) for r in rings],
          'outputs',num,'preserved ordered pairs',pairs,'minimal gap',gap)
