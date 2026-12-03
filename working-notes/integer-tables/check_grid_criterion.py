"""Check the common unit of rectangular prefixes and the alternating-run construction."""
from bisect import bisect_left
from collections import Counter
from itertools import product
from fractions import Fraction
from random import Random
from math import prod
from check_digital_cutoffs import tables, compatible_cuts


def common_units():
    counts = Counter()
    for rads in (rs for n in (3,4,5) for rs in product((2,3,4),repeat=n) if prod(rs)<=380):
        for owns in product((0,1),repeat=len(rads)):
            a,b = tables(rads,owns)
            compatible = sorted(compatible_cuts(rads,owns))
            units = [u for u in compatible if all(y % u == 0 for y in compatible if y >= u)]
            for x in compatible:
                ia,ib = bisect_left(a,x),bisect_left(b,x)
                assert ia*ib == x
                span = min(a[ia-1],b[ib-1])
                if not span:
                    continue
                assert any(span <= u <= x and x%u == 0 for u in units)
                counts['nontrivial exact reference cutoffs'] += 1
                if span>1:
                    counts['smaller diameter > 1'] += 1
            counts['digit factorizations'] += 1
    return counts


def prefix(x, widths, owner):
    if x <= 0:
        return 0
    sizes = [1]
    for j,(low,high) in enumerate(zip(widths,widths[1:])):
        sizes.append(sizes[-1]*(high//low if j%2==owner else 1))
    if x>=widths[-1]:
        return sizes[-1]
    def below(y,i):
        if y==0:
            return 0
        if y>=widths[i]:
            return sizes[i]
        low=widths[i-1]
        if (i-1)%2!=owner:
            return below(y,i-1)
        d,r=divmod(y,low)
        return d*sizes[i-1]+below(r,i-1)
    return below(x,len(widths)-1)


def check_counting():
    ctr = Counter()
    for rads in product((2,3,4,5),repeat=4):
        widths = [1]
        for r in rads:
            widths.append(r*widths[-1])
        a,b=tables(rads,(0,1,0,1))
        for x in range(1,widths[-1]+1):
            i,j=prefix(x,widths,0),prefix(x,widths,1)
            assert (i,j)==(bisect_left(a,x),bisect_left(b,x))
            assert i*j>=x
            ctr['individual prefix pairs']+=1
    print('Rank counts checked against explicit point lists:',dict(ctr))


def periodic():
    widths=[4**j for j in range(13)]
    for j in range(12):
        for x in (2*4**j,3*4**j):
            assert prefix(x,widths,0)*prefix(x,widths,1)==x
    print('Periodic ratios 3/2, 8/3: 24 exact cutoffs; d=2, preceding relative width=3/8')


def drifting():
    widths=[1]
    pivots=[18,44,100,224,500,1100]
    def x(j):
        return (1<<j)*j
    for k,n in enumerate(pivots):
        wanted=(1<<n)*(n+4+2*k)
        widths.append(((wanted+widths[-1]-1)//widths[-1])*widths[-1])
    tail=1500
    widths.append(((x(tail)+widths[-1]-1)//widths[-1]+1)*widths[-1])
    rows=[]
    for k,n in enumerate(pivots):
        e=pivots[k+1] if k+1<len(pivots) else tail
        ds=[]
        for j in range(n,e):
            y=x(j)
            z=prefix(y,widths,0)*prefix(y,widths,1)-y
            assert 0<=z
            if j<=n+4+2*k:
                assert z<=2**(j-n)*widths[k+1]-y
            else:
                assert z<widths[k+1]
            ds.append((1+z)/y)
        rows.append((n,e-1,round(max(ds),6),round(sum(ds),6)))
    print('Prescribed X_j=j*2^j; (first,last,max error,sum errors) by successive runs:',rows)


def cumulative():
    rng=Random(20261201)
    checked=0
    for _ in range(160):
        a={0}|{u for u in range(1,85) if rng.random()<0.28}
        b={0}|{u for u in range(1,85) if rng.random()<0.35}
        x,y=sorted(rng.sample(range(10,65),2))
        def distribution(n):
            h=Counter(i+j for i in a if i<n for j in b if j<n)
            total=sum(h.values())
            c=0
            d=Fraction(0)
            for k in range(2*n):
                c+=h[k]
                d=max(d,abs(Fraction(c,total)-Fraction(min(k+1,n),n)))
            return h,total,d
        u,t,du=distribution(x)
        v,s,dv=distribution(y)
        fx=Fraction(sum(n for k,n in u.items() if k<x),t)
        fy=Fraction(sum(n for k,n in v.items() if k<x),s)
        assert Fraction(t,s)*fx==fy
        assert abs(fy-Fraction(x,y))<=dv and 1-fx<=du
        assert Fraction(1)-Fraction(sum(n for k,n in v.items() if k<y),s)<=dv
        checked+=1
    print('Exact normalized CDF identities for nonuniform restricted tables:',checked)
    print('A={0}, B=5N at multiples of 5: hole density=4/5; CDF discrepancy=4/X')
    for x in (10,20,50,100,200):
        k=x//5
        ds=[abs(Fraction(t//5+1,k)-Fraction(t+1,x)) for t in range(x)]
        assert max(ds)==Fraction(4,x)


if __name__=='__main__':
    print('Common unit for all later exact cutoffs:',dict(common_units()))
    check_counting()
    periodic()
    drifting()
    cumulative()
