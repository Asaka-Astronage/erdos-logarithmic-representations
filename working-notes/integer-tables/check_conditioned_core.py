"""Constants for the hereditary core, exact small conditional probabilities, and repair components."""
from math import asin,ceil,exp,log,pi,sqrt,e
from itertools import combinations,product
from random import Random
from collections import Counter

def rate(k,mu):return k*log(k/mu)-k+mu
def pb_cap(k,mu,xmax):
    return exp(k*xmax/(1-xmax))/(sqrt(2*pi*k)*(1-mu/((1-xmax)*(k+1))))
sections=[(8,105,60,1),(16,121,60,1),(32,141,60,1),(64,166,60,1),
          (128,179,68,1),(210,221,82.5,.05),(211,400,82.5,1)]
xi=0
for bit,k,mu,tail in sections:
    loss=(1+4*sqrt(2*mu/pi)*2**(bit/2))*exp(-rate(k-1,mu))*tail
    xi+=loss
    print('cap loss contribution',bit,k,loss)
print('upper-tail prefactor',pb_cap(220,82.5,1e-12),'total forcing loss',xi)
assert xi<.0067 and pb_cap(220,82.5,1e-12)<.05
xi=.0067
def mean_lb(n,mu,cut):
    stop=max(sqrt(n)+1,cut+1)
    return 2*mu/pi*(pi/2-2*asin(sqrt(stop/n))-3/n)
low=sum(n*exp(-(1-xi)*b) for n,b in [(1523,12),(2**16,47.64),(2**32,55.21),(2**66,59.70)])
print('early hole union before 2^66',low)
# For medium and late intervals only take pairs above the coefficient-change threshold.
b66=mean_lb(2**66,60,0); b88=mean_lb(2**88,68,2**64); b150=mean_lb(2**150,82.5,2**128)
print('balanced mean cutoffs',b66,b88,b150)
def EZ(bits):
    bounds=[(min(bits,88),b66),(min(bits,150),b88),(min(bits,210),b150)]
    return sum(2*2**(power/2)*exp(-(1-xi)*b) for (power,b),start in zip(bounds,(66,88,150)) if power>start)
z6,z7=1e-8,.00032
print('weighted Markov failures',EZ(130)/z6,EZ(210)/z7)
assert low<.012 and EZ(130)/z6<.05 and EZ(210)/z7<.70

def repair(z,t,verbose=True):
    V=z/2**33
    gain=43*exp(2*t)/2**33+1610*exp(3*t)/2**66
    assert gain<.05
    lam=4.75*exp(t)*z*z
    d=9*exp(3*t)*V
    assert d<1
    term=43*z*(exp(t)-1)+1610*V*(exp(t)-1)**2
    term+=lam*exp(t)*(1+2*d*(1+exp(t))/(1-d))
    term+=10*exp(3*t)*V
    if verbose:print('repair bound',z,t,'tilt loss',gain,'extension',d,'log mgf',term)
    return term
total=low+EZ(130)/z6+EZ(210)/z7+.001
for bit,k,mu,thresh,z,t in ((128,179,68,199,z6,3),(210,221,82.5,235,z7,6.7)):
    logfail=bit*log(2)-rate(k,mu)-(thresh-2-k)*t+repair(z,t)
    total+=exp(logfail);print('shell failures',bit,logfail,exp(logfail))
# For k>=2^32 the near-regular mesh needs at most 17 sqrt(M) tests.
# Its window has length <=1.14 sqrt(k), hence core mean <8.3.
t=log(76/8.3)
win=log(17)+105*log(2)-76*t+8.3*(exp(t)-1)+6*z7*(exp(2*t)-1)
small=2**32*exp(-rate(76,8))
total+=small+exp(win)
print('window failures small and large',small,exp(win),'total upper bound',total)
assert total<.90

# Harris conditioning with nonuniform dyadic Bernoulli weights and disjoint previous pairs.
rng=Random(1925)
tests=0
for size in (5,6,7):
    masks=range(1<<size)
    for _ in range(15):
        ps=[rng.choice((.25,.5,.75)) for _ in range(size)]
        wt=[__import__('math').prod(ps[i] if m>>i&1 else 1-ps[i] for i in range(size)) for m in masks]
        forbidden=[rng.randrange(1,1<<size) for __ in range(3)]
        ok=lambda m:not any(m&f==f for f in forbidden)
        for i,j in combinations(range(size),2):
            target=(1<<i)|(1<<j)
            other=[x for x in range(size) if x not in (i,j)]
            prev=(1<<other[0])|(1<<other[1])
            yes=lambda m:ok(m) and (m&prev)!=prev
            den=sum(wt[m] for m in masks if yes(m))
            good=sum(wt[m] for m in masks if yes(m) and (m&target)==target)
            # The increasing union of obstructions triggered by filling target.
            loss=sum(wt[m] for m in masks if any((f&target) and (m&f&~target)==(f&~target) for f in forbidden))
            assert good+1.e-12>=den*ps[i]*ps[j]*(1-loss)
            tests+=1
print('Exact small hereditary conditional pair inequalities',tests)
