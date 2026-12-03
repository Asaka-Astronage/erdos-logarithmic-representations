"""Independent exact verification. Only the Python standard library is required."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
from verify_cycle import verify_cycles
from verify_triples import verify_prefixes, verify_trade


def read(name):
    return json.loads(Path(name).read_text())


def verify_mixture():
    spec=read('profile_8.json')
    assert len(spec)==7 and sum(row[0] for row in spec)==10000
    central=[F(1)]
    for j in range(1,50):
        central.append(central[-1]*F(2*j-1,2*j))
    profiles=[]
    mid_checks=0
    for weight,a,b in spec:
        assert weight>0 and a==[100] and len(b)==5 and sum(b)==100
        assert sum(-t for t in b if t<0)<=30
        p=[]
        for k in range(48):
            p.extend((central[k],sum(F(b[j],100)*central[k-j] for j in range(min(4,k)+1))))
        assert min(p)>=0 and max(p[1:])<=F(27,50) and max(p[46:])<=F(1,8)
        assert F(18,17)**4*F(13,9)<2
        for n in range(31,92):
            h=p[n//2] if n%2==0 else F(0)
            edges=[(p[i],p[n-i]) for i in range(1,(n+1)//2)]
            assert all(a+b<=1 for a,b in edges)
            V=sum(a*b for a,b in edges)
            assert V==1-p[n]-h*h/2 and V>0
            for w in {F(1),1-h/(2*(1-p[n]))}:
                assert 0<=w<=1
                lower=[];upper=[]
                for a,b in edges:
                    q=w*a*b/V
                    if q:
                        assert q<F(1,2) and a+b<1+q
                        lower.append((2-a-b)*q/((1-2*q)*(1+q-a-b)))
                        upper.extend((v-q)*(1-2*q)/((1-v)*q) for v in (a,b))
                    else: assert a+b<=1
                beta=(max(lower)+min(upper))/2
                assert 0<max(lower)<=beta<=min(upper)
                for a,b in edges:
                    q=w*a*b/V
                    def limits(v):
                        u=(v-q)/(1-q)
                        return u-(1-u)*q*beta/(1-2*q),u+(1-u)*q/(beta*(1-2*q))
                    lo,hi=limits(a)
                    other_lo,other_hi=limits(b)
                    assert min(lo,other_lo)>=0 and hi+other_hi<=1
                    mid_checks+=1
        profiles.append((F(weight,10000),p))
    for n in range(31):
        mean_convolution=sum(w*sum(p[i]*p[n-i] for i in range(n+1)) for w,p in profiles)
        assert mean_convolution<=2 and (n<18 or mean_convolution==2)
    first=sum(w*p[1] for w,p in profiles)
    third=sum(w*p[3] for w,p in profiles)
    assert sum(w*p[1]*p[3] for w,p in profiles)-first*third==-F(93208341,12500000000)
    # Sum all ordered representations directly in the stored atoms.
    finite=read('finite_m8.json')
    assert sorted(map(int,finite))==list(range(1,31))
    atoms=checks=0
    for n in range(1,31):
        counts=Counter(); total=0
        for bits,v in finite[str(n)]:
            assert 0<bits<1<<(n+1) and bits&1 and type(v)==int and v>0
            points=[i for i in range(n+1) if bits>>i&1]
            r=sum(i+j==n for i in points for j in points)
            assert int(n>=8)<=r<=3
            total+=v; atoms+=1
            for i,j in combinations(points,2):
                counts[i,j]+=v
        for i,j in combinations(range(n+1),2):  # i=0 records every singleton
            want=sum(w*p[i]*p[j] for w,p in profiles)
            assert counts[i,j]*want.denominator==total*want.numerator
            checks+=1
    assert F(27,50)*F(1,8)*F(128,111)<F(2,25)
    assert F(111,128)/F(27,50)>F(8,5)
    assert F(3,5)*(1-2*F(2,25))>F(1,2)
    assert 4*F(2,25)/(1-2*F(2,25))<F(1,2)
    print('M=8 finite rows 1..30:',atoms,'atoms,',checks,'moments verified')
    print('Seven profiles at targets 31..91:',mid_checks,'conditional edge bounds verified; n>=92 constants verified')


if __name__=='__main__':
    verify_mixture()
    verify_prefixes()
    verify_trade()
    verify_cycles()
