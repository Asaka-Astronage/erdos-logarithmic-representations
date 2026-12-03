"""Verify the infinite start-4 witness without its LP, Fourier or sampling software."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import gzip,json
ROOT=Path(__file__).resolve().parent
DATA=ROOT/'data'

def coefficients(N):
    c=[F(1)]
    for k in range(1,N//2+1):c.append(c[-1]*(2*k-1)/(2*k))
    p=[]
    for n in range(N+1):
        row=(42,22,29,2,5) if n%2 else (100,2,13,-1,-14)
        p.append(sum(F(a,100)*c[n//2-j] for j,a in enumerate(row) if j<=n//2))
    return p,c

def exact_table(law,dimension,root,targets):
    den=0; result=Counter()
    for mask,w in law:
        assert type(mask) is int and type(w) is int and w>0 and 0<=mask<1<<dimension
        assert not root or mask&1
        A=[j for j in range(dimension) if mask>>j&1]
        if root:
            r=Counter(i+j for i in A for j in A)
            assert all(int(t>=4)<=r[t]<=3 for t in targets)
        else:
            # Positions 0..8 encode X1..X9; positions 9..18 encode Y0..Y9.
            assert int(9 in A)+sum((i-1 in A and 9+i in A) for i in range(1,10))<=1
        den+=w
        for i in A:result[i,i]+=w
        for edge in combinations(A,2):result[edge]+=w
    assert den>0
    return result,den

def require_moment(table,den,key,v):
    assert table[key]*v.denominator==den*v.numerator,(key,v)

def endpoint_tests(a,b,q,beta):
    if q==0:return a+b<=1
    if q>=F(1,2):return False
    u=(a-q)/(1-q);v=(b-q)/(1-q)
    return (min(u-(1-u)*q*beta/(1-2*q),v-(1-v)*q*beta/(1-2*q))>=0
            and u+v+(2-u-v)*q/(beta*(1-2*q))<=1)

def verify():
    with gzip.open(ROOT/'start4.json.gz','rt') as f:d=json.load(f)
    p,c=coefficients(512)
    z=dict(zip(combinations(range(1,10),2),map(F,d['head_pairs']),strict=True))
    B=F(d['mirror']['B']);assert B==F(3,20)
    ti,den=exact_table(d['mirror']['law'],19,False,[])
    for j in range(19):
        for i in range(j+1):
            if i==j:v=p[i+1] if i<9 else B
            elif j<9:v=z[i+1,j+1]
            else:v=p[i+1]*B if i<9 else B**2
            require_moment(ti,den,(i,j),v)
    rows=d['rows'];end=max(map(int,rows));assert set(map(int,rows))==set(range(1,end+1))
    total=eqs=0
    for s in range(1,end+1):
        law=rows[str(s)];table,den=exact_table(law,s+1,True,[s]);total+=len(law)
        for j in range(1,s+1):
            for i in range(1,j+1):
                v=p[i] if i==j else z.get((i,j),p[i]*p[j])
                require_moment(table,den,(i,j),v);eqs+=1
    print('K3 M4 targets 1..%d: %d integer-weight atoms; %d exact moments.'%(end,total,eqs))
    print('Mirror law:',len(d['mirror']['law']),'atoms, 190 first/second moments; no simultaneous completions.')
    beta=F(1,3);nchecks=0
    for n in range(end+1,512):
        assert max(p[n-9:n+1])<=B
        h=p[n//2] if n%2==0 else F(0)
        D=sum(p[i]*p[n-i] for i in range(10))
        V=1-D-h*h/2
        assert V==sum(p[i]*p[n-i] for i in range(10,(n+1)//2)) and V>0
        assert 0<=1-h/(2*(1-D))<=1
        for i in range(10,(n+1)//2):
            j=n-i
            assert p[i]+p[j]<=1 and endpoint_tests(p[i],p[j],p[i]*p[j]/V,beta),(n,i)
            nchecks+=1
    assert 0<=min(p[:65]) and max(p[:65])<=1 and sum(p[:10])<5 and max(p[10:65])<F(3,10)
    assert c[0]/c[4]<4 and F(115,100)*c[28]<F(3,10) and F(115,100)*c[124]<F(1,16)
    assert 1-F(5,16)-F(1,512)>F(2,3)
    Q=F(9,320)
    assert F(9,20)*(1+beta/(1-2*Q))<1
    assert F(3,10)+F(1,16)+2*Q/(1-Q)*(1/(beta*(1-2*Q))-1)<1
    # Interval cuts: convolution excess has finite support; check remaining short lengths directly.
    conv=[sum(p[i]*p[s-i] for i in range(s+1)) for s in range(19)]
    extra=sum(max(F(0),v-2) for v in conv)
    assert extra<10
    for length in range(1,50):
        bound=isqrt(3*(2*length-1))
        assert max(sum(p[i:i+length]) for i in range(65))<=bound
        assert length*F(115,100)*c[28]<=bound
    print('K3 M4 targets %d..511: %d matching edge bounds; uniform n>=512 and interval cuts pass.'%(end+1,nchecks))
if __name__=='__main__':verify()
