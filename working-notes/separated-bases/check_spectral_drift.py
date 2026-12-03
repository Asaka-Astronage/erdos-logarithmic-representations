"""Exact finite checks of drift, folded spectra, and a macroscopic two-interval test."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random


def spectra(S,q):
    return [v for v in (lambda c:[c[h] for h in range(q)])(Counter((a+b)%q for a in S for b in S))]


def step(A,B):
    q=len(A);s=len(B)//q
    d=[sum(B[h::q])-s*A[h] for h in range(q)]
    plus=sum(max(0,x) for x in d);minus=sum(max(0,-x) for x in d)
    norm=sum((v-A[h%q])**2 for h,v in enumerate(B))
    assert norm==sum(x*x for x in B)-s*sum(x*x for x in A)-2*sum(x*y for x,y in zip(A,d))
    assert plus-minus==sum(B)-s*sum(A)
    return F(plus,len(B)),F(minus,len(B)),F(norm,len(B))


def main():
    n=lo=hi=0
    for a,b in product(range(1<<3),range(1<<6)):
        A=spectra([j for j in range(3) if a>>j&1],3)
        B=spectra([j for j in range(6) if b>>j&1],6)
        p,m,v=step(A,B);n+=1;lo+=bool(m);hi+=bool(p)
    rng=Random(95878)
    steps=alias=sharp=0
    for rep in range(90):
        q=3;fields=[[rng.randrange(5) for _ in range(q)]]
        for _ in range(4):
            q*=rng.choice([2,3]);fields.append([rng.randrange(5) for _ in range(q)])
        mu=lambda r:F(sum(r),len(r))
        var=list(map(lambda ab:step(*ab),zip(fields,fields[1:])))
        K=max(map(max,fields));u=sum(x[0] for x in var)
        assert sum(x[2] for x in var)<=K*(mu(fields[-1])+2*mu(fields[0])+2*u)
        for i,B in enumerate(fields):
            for l in range(1,i+1):
                A=fields[i-l];q=len(B);r=len(A);s=q//r
                norm=F(sum((x-A[h%r])**2 for h,x in enumerate(B)),q)
                assert norm<=l*sum(x[2] for x in var[i-l:i])
                for w in (q//16,q//8,q//5,q//3):
                    # Monotone blocks of exactly equal lengths at 0 and 1.
                    test=[int(h<w)-int(h>=q-w) for h in range(q)]
                    corr=sum(A[h%r]*v for h,v in enumerate(test))
                    assert abs(corr)<=sum(A)
                    alias+=1;sharp+=abs(corr)==sum(A)
                steps+=1
    example=[1,2,0,3]
    print("all pairs of tables at moduli 3,6",n,"positive drift",hi,"negative drift",lo)
    print("lagged energy tests",steps,"coarse alias bounds",alias,"exact equality",sharp)
    print("nonuniform same spectrum at two levels",step(example,example*2))


if __name__=="__main__":main()


def frequency_checks():
    from cmath import exp
    from math import pi
    checked=periodic=0;max_error=0.
    for n in (6,8,10,12):
        for mask in range(1<<n):
            if mask%7:continue
            S=[a for a in range(n) if mask>>a&1]
            R=spectra(S,n)
            for s in (x for x in range(2,n+1) if n%x==0):
                q=n//s
                means=[sum(R[h::q])/s for h in range(q)]
                var=sum((R[h]-means[h%q])**2 for h in range(n))/n
                rhs=sum(abs(sum(exp(2j*pi*k*a/n) for a in S))**4
                        for k in range(n) if k%s)/n**2
                max_error=max(max_error,abs(var-rhs))
                assert abs(var-rhs)<1.e-8
                periodic+=var==0;checked+=1
    for m in (4,7,13,21):
        q=m*m;T=set(range(m))|set(range(0,q,m))
        for s in (2,3):
            S=sorted(x+j*q for x in T for j in range(s))
            R=spectra(S,s*q)
            assert R==R[:q]*s and all(a in {x+y for x in T for y in T} for a in range(q))
    print("projection Fourier identities",checked,"exactly periodic",periodic,"maximum numerical discrepancy",max_error)
    print("no-window small-index counterexamples",8)
if __name__=="__main__":frequency_checks()


def entropy_checks():
    from itertools import permutations
    from math import log,log1p
    rng=Random(30023);tests=groups=relabel=0
    f=lambda x:(1+x)*log1p(x)
    fp=lambda x:1+log1p(x)
    for T in (1,3,7,12):
        cf=lambda x:f(min(T,x))+max(x-T,0)*fp(T)
        for x,y in product(range(32),repeat=2):
            u,v=min(T,x),min(T,y)
            b=cf(x)-cf(y)-fp(v)*(x-y)
            assert b+1.e-10>=f(u)-f(v)-fp(v)*(u-v)
            assert b+1.e-10>=((1+u)**.5-(1+v)**.5)**2
            tests+=1
        for z in range(250):
            a=[rng.randrange(22) for _ in range(6)]
            b=[rng.randrange(22) for _ in range(18)]
            c=[sum(b[h::6])/3 for h in range(6)]
            positive=sum(max(0,c[h]-a[h]) for h in range(6))/6
            negative=sum(max(0,a[h]-c[h]) for h in range(6))/6
            assert abs(negative-positive-(sum(a)/6-sum(b)/18))<1.e-10
            residual=sum(cf(x)-cf(a[k%6])-fp(min(T,a[k%6]))*(x-a[k%6]) for k,x in enumerate(b))/18
            exact=sum(map(cf,b))/18-sum(map(cf,a))/6+sum(fp(min(T,x))*(x-y) for x,y in zip(a,c))/6
            changes=sum(abs(min(T,x)-min(T,a[k%6])) for k,x in enumerate(b))/18
            assert abs(residual-exact)<1.e-10
            assert 4*(1+max(sum(a)/6,sum(b)/18))*residual+1.e-8>=changes*changes
            groups+=1
            if z<5:
                best=min(sum(max(0,x-y) for x,y in zip(c,pi)) for pi in permutations(a))
                assert abs(best-sum(max(0,x-y) for x,y in zip(sorted(c),sorted(a))))<1.e-6
                relabel+=1
    print("entropy supports",tests,"conditional energy identities",groups,"sorted relabel optima",relabel)
if __name__=="__main__":entropy_checks()
