"""Two marked shifts whose individual coordinates have multiplicity one."""
from itertools import combinations, product
from math import comb, prod, isqrt
from collections import Counter
from fractions import Fraction


def crt(xs,primes):
    q=prod(primes)
    return sum(x*(q//p)*pow(q//p,-1,p) for x,p in zip(xs,primes))%q


def table(primes):
    # Weight one: rotating its support gives an explicit disjoint partner.
    q=prod(primes)
    m=len(primes)
    widths=[p//2 for p in primes]
    def valid(z):
        residues=[z%p for p in primes]
        return all(r<2*a for r,a in zip(residues,widths)) and sum(
            r>=a for r,a in zip(residues,widths))<=1
    marked={z for z in range(q) if valid(z)}
    used_t,used_d1,used_d2=set(),set(),set()
    donors=[]
    for inners in product(*(range(a) for a in widths)):
        for i in range(m):
            x=crt([u+a*(l==i) for l,(u,a) in enumerate(zip(inners,widths))],primes)
            y=crt([u+a*(l==(i+1)%m) for l,(u,a) in enumerate(zip(inners,widths))],primes)
            assert x in marked and y in marked
            # Greedily choose a fresh original receiver and fresh offsets.
            j=(7*x+11*y)%q
            while j in used_t or (x-j)%q in used_d1 or (y-j)%q in used_d2:
                j=(j+1)%q
            used_t.add(j)
            used_d1.add((x-j)%q)
            used_d2.add((y-j)%q)
            donors.append((10*q+j,q+(x-j)%q,3*q+(y-j)%q))
            if len(donors)>=q//4:
                break
        if len(donors)>=q//4:
            break
    for role in range(2):
        assert len({t+d[role] for t,*d in donors})==len(donors)
    successes=sum((s+a)%q in marked and (s+b)%q in marked
                  for s,_,_ in donors for _,a,b in donors)
    for t,a,b in donors:
        cut=t//2+1
        assert 2*cut<=t+a<t+b<4*cut
        assert (t+a)%q in marked and (t+b)%q in marked
    # Compare one exact CRT translation count with coordinatewise convolution.
    t,a,b=donors[0]
    total=Counter({(0,0):1})
    for p,h in zip(primes,widths):
        add=Counter((int(x>=h),int((x+b-a)%p>=h))
                    for x in range(2*h) if (x+b-a)%p<2*h)
        nxt=Counter()
        for (i,j),u in total.items():
            for (k,l),v in add.items():
                nxt[i+k,j+l]+=u*v
        total=nxt
    exact=sum(ways for (i,j),ways in total.items() if i<=1 and j<=1)
    assert exact==sum((s+a)%q in marked and (s+b)%q in marked for s in range(q))
    print("CRT",q,"donors",len(donors),"passing",successes,"out of",len(donors)**2,
          "one donor full-period returns",exact)


def bound(m):
    r=isqrt(m)
    assert r*r==m
    top=m//2-r
    mass=Fraction(sum(comb(m,k) for k in range(m//2-2*r,top+1)),2**m)
    tails=[]
    for k in range(m//2-2*r,top+1):
        e=m-2*k
        tails.append(Fraction(sum(comb(e,j) for j in range(e//2-r+1)),2**e))
    print("dimension",m,"usable-string layer mass",float(mass),"common-shift upper",float(max(tails)))


if __name__=="__main__":
    table((3,5,7))
    table((3,5,7,11,13))
    for m in (64,256,1024,4096):
        bound(m)
