"""Enclose the endpoint margins using standard-library Decimal with outward rounding."""
from decimal import Decimal, getcontext
getcontext().prec=60

class Interval:
    def __init__(self, low, high=None):
        self.lo=Decimal(low)
        self.hi=self.lo if high is None else Decimal(high)

    @staticmethod
    def outward(low,high):
        return Interval(low.next_minus(), high.next_plus())

    def __add__(self, other):
        return self.outward(self.lo+other.lo, self.hi+other.hi)

    def __sub__(self, other):
        return self.outward(self.lo-other.hi, self.hi-other.lo)

    def __mul__(self, other):
        vals=[a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return self.outward(min(vals),max(vals))

    def __truediv__(self, other):
        assert other.lo>0
        return self*self.outward(1/other.hi,1/other.lo)

    def __pow__(self,n):
        assert n>=0
        out=Interval(1); a=self
        while n:
            if n&1: out=out*a
            n//=2
            if n: a=a*a
        return out

    def sqrt(self):
        return self.outward(self.lo.sqrt(),self.hi.sqrt())

    def log(self):
        return self.outward(self.lo.ln(),self.hi.ln())

one,two,three=map(Interval,(1,2,3))
for cap,N,lo,hi in [(4,20902,'0.00017175926','0.00017175928'),(5,21808,'0.00002304236','0.00002304238')]:
    rho=one-Interval(5)/Interval(N)
    S=(one-rho**(2*N+2))/(one-rho**2)
    x0=((one+Interval(8)*S).sqrt()-one)/two
    assert (S+three*x0).lo>Decimal('2.25')
    L=(one+(two*rho.sqrt()/(one-rho)).log())/(two*rho.sqrt())
    G=x0-(S+three*x0).sqrt()-three*(one+rho**(N+1))*L-Interval(cap)*rho**(N+1)/(one-rho**2).sqrt()
    assert Decimal(lo)<G.lo<=G.hi<Decimal(hi)
    print(cap,N,'margin in',lo,hi)
