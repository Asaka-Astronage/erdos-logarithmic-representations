"""Verify gap test polynomial and common divisors of exact finite interval products."""
from cmath import exp
from itertools import combinations
from math import ceil,cos,gcd,pi,sin,sqrt

def gap_test(r):
    u={j:sqrt(2/r)*sin(pi*j/r) for j in range(1,r)}
    co={k:sum(v*u.get(j-k,0) for j,v in u.items()) for k in range(2-r,r-1)}
    poly={k:(co.get(k-1,0)+co.get(k+1,0))/2-cos(2*pi/r)*co.get(k,0)
          for k in range(1-r,r)}
    assert abs(poly[0]-(cos(pi/r)-cos(2*pi/r)))<1e-11
    assert sum(map(abs,poly.values()))*r<25
    assert poly[0]*r*r>7
    for j in range(121):
        x=1/r+(1-2/r)*j/120
        value=sum(v*exp(2j*pi*k*x) for k,v in poly.items())
        assert value.real<1e-10 and abs(value.imag)<1e-10
    return r*sum(map(abs,poly.values()))

def exact_length(side,n):
    # Greedy division of a full interval by a fixed true first factor.
    coeff=[0]*n; other=[]
    for i in range(n):
        if coeff[i]==1:continue
        if coeff[i] or i+side[-1]>=n:return False
        other.append(i)
        for x in side:
            if coeff[x+i]:return False
            coeff[x+i]+=1
    return True

if __name__=='__main__':
    vals=[gap_test(r) for r in range(4,101)]
    print('Gap polynomial degrees 3..99, real mesh tests',len(vals)*121,'maximum r times coefficient norm',max(vals))
    exact=0;base=0
    for width in range(1,11):
        for mask in range(1<<(width-1)):
            side=(0,*[j for j in range(1,width) if mask>>(j-1)&1],width)
            na=[n for n in range(width+1,101) if exact_length(side,n)]
            if len(na)<2:continue
            base+=1
            for n,m in combinations(na,2):
                common=gcd(n,m)
                assert width<common and exact_length(side,common)
                assert n//common<n/width
                exact+=1
    print('Exact common interval factors:',base,'pairs of widths',exact)
    # Consecutive convergents to sqrt(2)-1 give genuine near coincidences.
    a,b=0,1
    for _ in range(12):
        a,b=b,2*b+a
        x=(sqrt(2)-1)*b
        assert abs(x-round(x))*b>.33
    print('Quadratic-irrational linewidth comparison: 12 denominators checked')

def approximated_cell(width,cycles,step):
    # Conditional on one cell, compare the two translated uniforms with a uniform cell.
    b=width/cycles
    slab=b-step
    knots=sorted({0,slab,step,b})
    signed=0.0; peak=0.0; absolute=0.0
    for x,y in zip(knots,knots[1:]):
        mid=(x+y)/2
        den=(int(mid<slab)+int(mid>step))/(2*slab)
        dy=(den-1/b)*(y-x)
        signed+=dy; peak=max(peak,abs(signed)); absolute+=abs(dy)
    assert abs(signed)<1e-12
    return peak/cycles, absolute/2

if __name__=='__main__':
    lam=sqrt(2)-1
    p,q=2,5
    for i in range(6):
        w=1/(2*q)
        cdf,tv=approximated_cell(lam,p,w)
        assert .1<cdf/w**3<30 and .1<tv/w**2<15
        print('width approximation',p,q,'CDF/width^3',round(cdf/w**3,6),'TV/width^2',round(tv/w**2,6))
        p,q=q,2*q+p
