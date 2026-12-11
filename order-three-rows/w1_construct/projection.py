"""Hermite power sums and the common scalar projection of torus7."""
from fractions import Fraction as F
from math import factorial, prod
from curves import torus7
from bench import PRIMES, np, write_csv


def coeff(k):
    m=F(2*k-1,7)
    out=F(0)
    for c in range(k//3+1):
        for b in range((k-3*c)//2+1):
            a=k-3*c-2*b
            out+=prod(m-i for i in range(a+b+c))*(-F(21,5))**a*7**b*(-7)**c/(
                factorial(a)*factorial(b)*factorial(c))
    return out


def main():
    exact=[coeff(k) for k in range(7)]
    rows=[]
    for p in PRIMES:
        d=-3
        val=np.array([(pow(t,7,p)*pow(7,-1,p)-3*d*pow(t,5,p)*pow(5,-1,p)
                        +d*d*t**3-d**3*t)%p for t in range(p)])
        m=2*((p-1+13)//14)
        k=(7*m-p+1)//2
        val_sum=sum(pow(int(u),m,p) for u in val)%p
        c=exact[k]
        predicted=-(c.numerator*pow(c.denominator,-1,p))*pow(d,k,p)*pow(7,-m,p)%p
        assert val_sum==predicted!=0
        curves,_=torus7(p,False)
        keep=np.array([(j*j-d)%p!=0 for j in range(p)])
        vals=val[keep]
        j=np.flatnonzero(vals)[0]
        for curve in curves:
            observed=(curve[:,0]-d*curve[:,2])%p
            scale=int(observed[j])*pow(int(vals[j]),-1,p)%p
            assert scale and np.all(observed==scale*vals%p)
        rows.append(dict(p=p,m=m,k=k,coefficient=str(c),power_sum=val_sum,
                         projection_values=len(np.unique(val))))
    print([str(c) for c in exact])
    write_csv('projection.csv',rows)

if __name__=='__main__':
    main()
