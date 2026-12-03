"""Independent small checks for the triple count and the common-endpoint cut bound."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def ordered_peak(points):
    return max(Counter(x+y for x in points for y in points).values(), default=0)


def histogram(points):
    return Counter(x+y for x,y in combinations(points,2))


def choose_blocks(L, Y, targets):
    left=[y for y in Y if 4*y <5*L]
    return [[(s-y,) for y in left] if 2*s>=3*L else
            [(a,s-a) for a in range(max(0,s-L+1),(s+1)//2)] for s in targets]


def check_triples():
    rng=Random(20261203)
    tests=mixed_cases=violating=both_positive=0
    max_fraction=Fraction(0)
    for L in (6,8,10):
        for _ in range(100):
            Y=sorted(rng.sample(range(L,3*L),rng.randint(5,L+2)))
            uy=histogram(Y)
            rows=[n for n in range(2*L,4*L) if uy[n]==2]
            if not rows or not any(4*y<5*L for y in Y):
                continue
            targets=sorted(rng.sample(range(L,2*L),3))
            blocks=choose_blocks(L,Y,targets)
            denom=1
            for menu in blocks:
                denom*=len(menu)
            if not denom:
                continue
            ys=set(Y)
            direct=bad=0
            for choices in product(*blocks):
                lows=[v for pair in choices for v in pair]
                extra=Counter(x+y for x in lows for y in Y)
                direct+=sum(c*(c-1)*(c-2)//6 for n in rows if (c:=extra[n])>=3)
                bad+=any(sum(n-x in ys for x in set(lows))>=3 for n in rows)
            predicted=Fraction(0)
            for n in rows:
                coef=[Fraction(1),0,0,0]
                for menu in blocks:
                    hits=[sum(n-x in ys for x in pair) for pair in menu]
                    p=Fraction(sum(hits),len(menu))
                    q=Fraction(sum(c*(c-1)//2 for c in hits),len(menu))
                    coef=[coef[j]+(p*coef[j-1] if j>=1 else 0)
                          +(q*coef[j-2] if j>=2 else 0) for j in range(4)]
                predicted+=coef[3]
            assert predicted==Fraction(direct,denom) and direct>=bad
            tests+=1
            mixed_cases+=any(2*s>=3*L for s in targets) and any(2*s<3*L for s in targets)
            violating+=bad>0
            both_positive+=0<bad<denom
            max_fraction=max(max_fraction,Fraction(bad,denom))
    print('exact cubic checks:',tests,'mixed types:',mixed_cases,'positive bad probability:',violating,
          'both outcomes:',both_positive,'largest bad probability:',max_fraction)


def maxdiff(Y):
    return max(Counter(b-a for a,b in combinations(Y,2)).values(),default=0)


def local_model():
    # A product of two integer Sidon digits has at most two strict representations.
    for p in (5,11,23,43):
        V=[2*p*i+i*i%p for i in range(p)]
        Q=4*p*p+1
        L=4*Q*Q
        Y=sorted(L+a+Q*b for a in V for b in V)
        assert max(histogram(Y).values())==2 and maxdiff(Y)==p
        rng=Random(9+p)
        targets=[L+2,L+L//3,2*L-97,2*L-19,2*L-1]
        # Each model has a list of prospective first labels before the trials begin.
        want=[1,4,1,4,4]
        left=[y for y in Y if 4*y<5*L]
        high=histogram(Y)
        ok=0
        for _ in range(100):
            X=set()
            for s,count in zip(targets,want):
                if 2*s>=3*L:
                    X.update(s-y for y in rng.sample(left,count))
                else:
                    for a in rng.sample(range(max(0,s-L+1),(s+1)//2),count):
                        X.update([a,s-a])
            added=histogram(X)
            added.update(x+y for x in X for y in Y)
            ok+=all(added[s]+high[s]==w for s,w in zip(targets,want)) and all(
                k+high[n]<=4 for n,k in added.items())
        print('small moving differences:',p,'L:',L,'left:',len(left),'maxdiff:',p,'success:',ok,'/ 100')


def cut_check():
    # Two independent tests of whether removing the low partners changes a terminal sum.
    checked=untouched=0
    values=(0,1,2,3,4,5,6,7,8,9)
    for mask in range(1<<len(values)):
        pts={a for a in values if mask & (1<<a)}
        for L in (3,4):
            Y={y for y in pts if L<=y<4*L}
            r=histogram(Y)
            for n in range(2*L,4*L):
                if r[n]!=2:
                    continue
                D={x for x in pts if x<L and n-x in Y}
                for h in (1,2,3):
                    recorded=any(2*L-h<=x+y<2*L for x in D for y in pts)
                    small=set(range(2*L-h,2*L))
                    old=Counter(a+b for a in pts for b in pts if a+b in small)
                    new=Counter(a+b for a in pts-D for b in pts-D if a+b in small)
                    assert recorded==(old!=new)
                    checked+=1
                    untouched+=not recorded
    print('cut deletion tests:',checked,'identical terminal spectra:',untouched)
    for N in (4096,16384,65536):
        # Deterministic position control. It is neither assumed to cover nor to satisfy the cap.
        from math import pi,sqrt
        pts={int(pi*j*j/16) for j in range(int(sqrt(6*N*16/pi))+1)}
        B=sorted(x for x in pts if N<=x<5*N/2)
        double=sorted(n for n,c in histogram(B).items() if c==2)
        pick=double[len(double)//2]
        endpoints={x for x in pts if 2*x<pick and pick-x in pts}
        start=pick//4+1
        cuts=range(start,start+N//8)
        h=4
        touched=set()
        for x in endpoints:
            for y in pts:
                t=x+y
                for L in range(t//2+1,(t+h)//2+1):
                    if L in cuts and x<L<=pick-x:
                        touched.add(L)
        by_scan=sum(any(2*L-j-x in pts for x in endpoints if x<L<=pick-x
                        for j in range(1,h+1)) for L in cuts)
        assert by_scan==len(touched)
        print('position control:',N,'n:',pick,'terminal width:',h,'touched/total:',by_scan,'/',len(cuts))


if __name__=='__main__':
    check_triples()
    local_model()
    cut_check()
