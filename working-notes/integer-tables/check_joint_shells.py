"""Numerical bounds for a single core through the eighth shell, with prefix repair."""
from math import asin,e,exp,log,pi,sqrt

def rate(k,mu):
    return k*log(k/mu)-k+mu

def cap_factor(k,mu,v):
    return exp(k*v/(1-v))/(sqrt(2*pi*k)*(1-mu/((1-v)*(k+1))))

def coeff(mu):
    return sqrt(2*mu/pi)

def lower(bit,mu,cut):
    n=2**bit
    return 2*mu/pi*(pi/2-2*asin(sqrt(max(sqrt(n)+1,cut+1)/n))-3/n)

prefix=2**210
last=2**512
xi=.0081
slices=[(8,105,60,60,1),(16,121,60,60,1),(32,141,60,60,1),(64,166,60,60,1),
        (128,179,68,68,1),(211,221,82.5,82.5,.043),
        (256,221,sqrt(60*82.5),82.5,.05),(512,268,60.001,82.5,.05)]
loss=0
for bit,k,mu,peak,factor in slices:
    if factor<1: assert cap_factor(k-1,mu,1e-12)<factor
    piece=(1+4*coeff(peak)*2**(bit/2))*factor*exp(-rate(k-1,mu))
    loss+=piece
    print('insertion',bit,piece)
loss+=2*(2**16+100)*exp(-rate(74,8.3))
print('total',loss)
assert loss<xi
assert 60+2*(coeff(82.5)*coeff(60)-coeff(60)**2)*asin(sqrt(prefix/2**256))<60.001
low=sum(n*exp(-(1-xi)*b) for n,b in [(1523,12),(2**16,47.64),(2**32,55.21),(2**66,59.70)])
bounds=[lower(66,60,0),lower(88,68,2**64),lower(150,82.5,2**128)]
def ez(bit):
    return sum(2*2**(min(end,bit)/2)*exp(-(1-xi)*b) for lo,end,b in zip((66,88,150),(88,150,210),bounds) if bit>lo)

def graph(z,t):
    v=z/2**33
    gain=43*exp(2*t)/2**33+1610*exp(3*t)/2**66
    assert gain<.056
    # Keep the actual first-edge factor, including when t is changed.
    lam=4.5*(1+gain)*exp(t)*z**2
    d=9*exp(3*t)*v
    return (43*z*(exp(t)-1)+1610*v*(exp(t)-1)**2
            +lam*exp(t)*(1+2*d*(1+exp(t))/(1-d))+10*exp(3*t)*v)

z6,z=1e-8,.00035
print('prefix conditions',low,ez(130)/z6,ez(210)/z)
risk=low+ez(130)/z6+ez(210)/z+.002
for bit,k,mu,T,t,mass,pref in ((128,179,68,199,3,z6,1),(211,221,82.5,235,6.55,z,.044)):
    if pref<1:
        mm=mu/(1-1e-12)
        r=exp(-t)*k/mm
        c0=exp(rate(k,mu)-rate(k,mm))/sqrt(2*pi*k)*(1/(1-mm/(k+1))+r/(1-r))
        print('truncated Poisson prefactor',c0)
        assert c0<pref
    fail=pref*exp(bit*log(2)-rate(k,mu)-(T-2-k)*t+graph(mass,t))
    print('prefix repair cap risk',bit,fail)
    risk+=fail
tw=log(76/8.3)
window=17*2**105*exp(-76*tw+8.3*(exp(tw)-1)+6*z*(exp(2*tw)-1))
print('window risk',window)
risk+=window
for Y,k,mu,T in ((2*prefix,221,sqrt(60*82.5)+.002,235),(2**256,268,60.003,279)):
    ell=T-1-k
    gap=Y-prefix
    top=2*gap*exp(-rate(k,mu))*(2*e*coeff(60)*z/ell*sqrt(prefix/gap))**ell
    print('late caps risk',round(log(Y,2)),top)
    risk+=top
print('sum probability before residual cost',risk)
for bit in (256,512):
    cost=8*(1+2**(bit/8))*exp(-(1-xi)*59.99)
    print('late raw holes J',7 if bit==256 else 8,'mean',cost,'upper',cost*20)
print('total joint risk',risk+.10)
assert risk+.10<1
