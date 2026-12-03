"""Local mixed endpoints, bounded rational resonances, and exact independent pairs."""
from fractions import Fraction
from random import Random
from collections import Counter
from math import log


def powers(b,n):
    return [b**i for i in range(n+1)]


def nearby(u,v):
    xs=powers(u,240)
    ys=powers(v,450)
    batch=[]
    for start in range(3,170):
        picked=None
        for i in range(start,min(start+60,len(xs))):
            y=next((y for y in ys if y>=xs[i]),None)
            if y and 5*xs[i]<4*y and 4*y<7*xs[i]:
                picked=(i,y)
                break
        assert picked
        i,y=picked
        batch.append((i-start,xs[i],y))
    top=max(x for _,x,_ in batch if x.bit_length()<180)
    maxgap=max(step for step,_,_ in batch)
    near=sorted(set((x,y) for step,x,y in batch if x>=2**20))
    residues=[(min(abs(Fraction(k*x,y)-round(Fraction(k*x,y))) for k in range(1,17)),x)
              for x,y in near]
    e,x=min(residues)
    assert all(e>0 for e,x in residues)
    print(f'{u},{v}: starts={len(batch)}, max wait={maxgap}, later distinct pairs={len(near)}, smallest gap up to denominator 16={float(e):.6g}')


def local():
    rng=Random(28071201)
    stats=Counter()
    for _ in range(300):
        x,y=sorted(rng.sample(range(18,53),2))
        if y>2*x:continue
        a={0}|{i for i in range(1,y) if rng.random()<.24}
        b={0}|{i for i in range(1,y) if rng.random()<.35}
        ax={i for i in a if i<x}
        bx={i for i in b if i<x}
        av=Fraction(len(a)-len(ax),len(a));bv=Fraction(len(b)-len(bx),len(b))
        outside=Fraction(sum(i+j>=y for i in a for j in b),len(a)*len(b))
        assert min(av,bv)**2<=av*bv<=outside
        short,long=(ax,b) if av<=bv else (bx,a)
        # At the large endpoint replace only the slower marginal by its restriction.
        true=Counter(Fraction(i+j) for i in a for j in b)
        shared=Counter(Fraction(i+j) for i in short for j in long)
        s=sum(shared.values());t=sum(true.values())
        tv=sum(abs(Fraction(true[k],t)-Fraction(shared[k],s)) for k in true)/2
        assert tv<=min(av,bv)
        stats['pairs']+=1
    print('Small tables, shared-factor replacement in total variation:',dict(stats))


if __name__=='__main__':
    for u,v in ((2,3),(2,5),(3,4),(6,10),(12,18)):
        nearby(u,v)
    local()
    print('Dependent control 4,8: 4^(3j)=8^(2j) exactly for all j=1..60')
    assert all(4**(3*j)==8**(2*j) for j in range(1,61))

def phase_runs():
    # A finite tile plus translates of two exact complements, with sparse switches.
    p=(0,1,4,5)
    d=8
    for scale in (85,160,513):
        cuts=[13,55,89,137,211,377]
        b={n for n in range(scale+50) if (n-sum(t<=n for t in cuts))%8 in (0,2)}
        f=Counter(a+y for a in p for y in b)
        bad={n for n in range(scale+40) if f[n]!=1}
        transfers={n for n in range(scale) if (n in b)!=((n+d) in b)}
        assert all(any(abs(v-n)<=32 for v in bad) for n in transfers)
        print('Finite tile sparse phase changes, X, bad sums, fixed-shift exceptions:',scale,len(bad),len(transfers))


if __name__=='__main__':
    phase_runs()

def exact_mantissas():
    count=0
    for u,v in ((2,3),(2,7),(3,4),(3,5),(6,10)):
        for p in range(1,u):
            for q in range(1,v):
                unit=Fraction(7,19)
                first,second=p*unit,q*unit
                assert first/u<unit and second/v<unit
                grid=[first*u**i for i in range(6)]+[second*v**i for i in range(6)]
                assert all((w/unit).denominator==1 for w in grid)
                h=grid[2]/grid[8]
                assert h==Fraction(p,q)*Fraction(u**2,v**2)
                # Among low-denominator rationals the limit identifies the unique near value.
                cap=h.denominator+5
                eps=Fraction(1,12*cap*h.denominator)
                for k in range(1,cap+1):
                    z=round(k*(h+eps))
                    if abs(Fraction(z,k)-(h+eps))<=2*eps:
                        assert Fraction(z,k)==h
                count+=1
    print('Exact first multiples and the isolated rational near a measured ratio:',count)
    bins=powers(3,900)
    best=None
    for a in range(1,1201):
        x=2**a
        near=bisect_left(bins,x)
        for b in (near-1,near):
            if b<1 or b>=len(bins):continue
            y=bins[b]
            error=Fraction(abs(x-y),min(x,y))
            if best is None or error<best:
                best=error
                if a>=10:print('2,3 alignment record (a,b,error):',a,b,f'{float(error):.7g}')


if __name__=='__main__':
    from bisect import bisect_left
    exact_mantissas()
