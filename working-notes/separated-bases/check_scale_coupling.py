"""Finite checks for independent and synchronized rounded scales in Singer two-table interfaces."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'20261130-0256_et_exc_r2'))
from check_geometry import make


def lifted(p,h,m):
    return {x + m*((a+z)%m) for x,a in zip(p,h) for z in p}


def raw(p,v,h,m):
    x=m*m
    d=lifted(p,h,m)
    w=lifted(v,v,m)
    return ({a+j*x for j in (1,3,5,7,9) for a in d}
            | {a+j*x for j in (1,2) for a in w})


def down(s,x,k):
    return {a*x//(x+k)+j for a in s for j in (0,1)}


def shifts(s,x,l):
    return {a+3*x*j for a in s for j in range(l)}


def all_sums(a,b):
    return Counter(x+y for x in a for y in b)


def dispersion(m,tables):
    x=m*m
    max_ratio=0
    checked=0
    for pts in tables:
        for k in range(x+1):
            bins=Counter((p*(x+k)//x)%m for p in pts)
            ordered=sum(z*(z-1) for z in bins.values())
            checked+=1
            if k==0:total=0
            total+=ordered
        ratio=total*m/((x+1)*len(pts)**2)
        assert ratio<=12
        max_ratio=max(max_ratio,ratio)
    return checked,max_ratio


def cases(p0,d):
    m,p,v,_=make(p0,d,301130)
    p=sorted(p);v=sorted(v);x=m*m
    ident=lifted(p,p,m)
    old0=raw(p,v,p,m)
    sample=list(permutations(p))[:(3 if m<10 else 2)]
    trial=[sorted(ident),[3*x+j*m for j in range(m)],[x+j*m+j*j%m for j in range(m)]]
    checked,ratio=dispersion(m,trial)
    targets=carries=upper=0;common=[]
    for perm in sample:
        old=raw(p,v,perm,m)
        for k in {0,x//4,x//2,x}:
            # Every qualifying ordinary pre-scale target has at most two physical
            # images; for a common image its preimages are in a short integer interval.
            s=trial[2];scaled={b*(x+k)//x:b for b in s}
            sources=lifted(p,perm,m)
            image={}
            for a in sources:
                for b,j in scaled.items():
                    n=a+b;v0=j+a*x//(x+k)
                    image.setdefault(n,set()).add(v0)
                    assert n*x//(x+k)<=v0<=n*x//(x+k)+1
                    carries+=1
            reverse=Counter(v0 for vals in image.values() for v0 in vals)
            assert max(map(len,image.values()))<=2 and max(reverse.values())<=4
            targets+=len(image)
            if m>10:continue
            a=shifts(down(old,x,k),x,2)
            b=shifts(down(old0,x,k),x,4)
            aa=all_sums(a,a);bb=all_sums(b,b);ab=all_sums(a,b)
            y=1<<(3*x-1).bit_length()
            assert all(aa[n] for n in range(y,2*y))
            assert all(bb[n] for n in range(2*y,4*y))
            common.append((max(aa.values()),max(bb.values()),max(ab.values())))
            # Rounded sums of base representatives have a bounded set of preimages.
            kk=max(all_sums(old,old0).values())
            assert max(ab.values())<=2*4*4*7*kk
            upper+=1
    print('order',p0**d,'grid/sets',checked,'max mean quadratic mass ratio',round(ratio,5),
          'ordinary targets',targets,'rounding incidences',carries,
          'synchronized pairs',upper,'peak ranges',
          [(min(z[j] for z in common),max(z[j] for z in common)) for j in range(3)] if common else [])


if __name__=='__main__':
    cases(2,1)
    cases(2,2)
