"""Exact evaluation on every target of the discriminant in REPORT.md."""
from bench import PRIMES, curve_k, np, sum_counts, write_csv


def disc(a,b,c,d):
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d


def main():
    assert disc(2916,30618,107163,36450)==-3*774840978**2
    rows=[]
    for p in PRIMES:
        X,Y,Z=np.ogrid[:p,:p,:p]
        x=X*pow(27,-1,p)%p
        h=(810*x*x-Y)*pow(324,-1,p)%p
        A=(2916*x+216)%p
        B=(30618*x*x+4536*x-5)%p
        C=(107163*x**3+22464*x*x+x+540*h-Z)%p
        D=h*(29160*x*x+4320*x+7-5832*h)%p
        delta=disc(A,B,C,D)%p
        chars=np.array([0 if not n else (1 if pow(n,(p-1)//2,p)==1 else -1) for n in range(p)])
        sign=chars[delta]
        count=sum_counts(curve_k(p),p).reshape((p,)*3)
        ok=(A!=0)&(D!=0)&(sign!=0)
        assert np.all((count[ok]==1)==(sign[ok]==-1))
        assert np.all(np.isin(count[ok],[0,1,3]))
        for name,ix in [('swap_yz',(0,2,1)),('cycle',(1,2,0))]:
            part=sign.transpose(ix); both=(sign!=0)&(part!=0)
            rows.append(dict(name=name,p=p,regular_checked=int(ok.sum()),
                        equal_nonzero=int((both&(sign==part)).sum()),
                        opposite_nonzero=int((both&(sign!=part)).sum()),
                        only_one_zero=int(((sign==0)!=(part==0)).sum())))
    write_csv('discriminants.csv',rows)

if __name__=='__main__':
    main()
