"""Exact bounds for the Schwarz triangle (2,3,30) random holomorphic section."""
from math import isqrt, factorial
from fractions import Fraction as F
from eta_bound import PL,PU

den=10**20
def root_l(x):return F(isqrt((x*den**2).__floor__()),den)
def root_u(x):return root_l(x)+F(1,den)

def check():
    inner,outer,R=F(808,1000),F(833,1000),F(97,100)
    lo,hi=PL/30,PU/30
    # Hyperbolic cosines of the inradius and circumradius. sin x >= x-x^3/6.
    sh=hi
    sl=lo-hi**3/6
    ch=1-lo**2/2+hi**4/24
    cosh_in_lo=1/(2*sh)
    cosh_out_hi=ch/(sl*root_l(F(3)))
    assert inner**2<(cosh_in_lo-1)/(cosh_in_lo+1)
    assert outer**2>(cosh_out_hi-1)/(cosh_out_hi+1)
    assert 2*inner/(1+inner**2)>R and inner**2<F(2,3)<outer**2
    def k(r):
        z=(r/R)**30
        return 2*z/(1-z)
    vmax=2/(3*root_l(F(3)))
    fR=R**2*root_l(1-R**2)
    logbound=F(521,1000)
    assert vmax/fR < sum(logbound**j/factorial(j) for j in range(8))
    amax=logbound/(1-k(outer))
    delta=amax*k(outer); dc=amax*k(inner)
    assert delta<F(112,10000) and dc<F(45,10000)
    a=F(59,20)
    top=a*vmax
    bot=a*min(r**2*root_l(1-r**2) for r in (inner,outer))
    assert bot*(1-delta)>1
    # With u equal to squared disk radius, normalized radial area is du/(2(1-u)^2).
    shell=1-inner**2/(2*(1-inner**2))
    log3=2*sum(F(1,(2*j+1)*2**(2*j+1)) for j in range(30))+2*F(1,61*2**61)/(1-F(1,4))
    first=4/root_u(F(3))-2
    second=(log3-F(8,9))/2
    base=1-2*a*first+a*a*second
    geom=shell*((top-1)**2-(bot-1)**2)
    edge=shell*((top/(1-delta)-1)**2-(top-1)**2)
    core=2*(top/(1-dc))**2*dc**2
    discrepancy=base+geom+edge+core
    assert 0<discrepancy<1
    bound=1/(1-discrepancy)
    print("triangle law C <",-((-bound*10**9)//1),"/ 10^9")
    assert bound<F(1095779516,10**9)<F(137,125)
    return bound

if __name__=="__main__":check()
