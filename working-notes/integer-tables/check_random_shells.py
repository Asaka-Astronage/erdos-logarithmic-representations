"""Finite checks for the Bernoulli witness. All estimates in the proof have slack."""
from fractions import Fraction
from math import asin, ceil, exp, floor, log, pi, sqrt
from random import Random

C = Fraction(20, 3)
mu = pi * float(C) ** 2 / 2
print('mean upper bound', mu)
upper_total = 0.
for j in range(1, 7):
    start = 2 ** (2 ** j)
    end = min(start ** 2, 2 ** 99)
    threshold = 1 + ceil(76 * (1 + log(start)) ** .25)
    t = threshold - 1
    rate = t * log(t / mu) - t + mu
    fail = 0 if j == 1 else (end-start)*exp(-rate)
    upper_total += fail
    print('shell',j,'start log2',2**j,'end log2',round(log(end,2)),
          'threshold',threshold,'rate',round(rate,6),'upper failures <=',round(fail,8))
print('total upper',upper_total)

lower_total = 0.
for low, high in [(1600,2**16),(2**16,2**32),(2**32,2**64),(2**64,2**99)]:
    loss = 2 * asin(sqrt((sqrt(low)+1)/low)) + 3/low
    bound = float(C)**2 * (pi/2-loss)
    fail=(high-low)*exp(-bound)
    lower_total+=fail
    print('coverage range',low,high,'mu >=',round(bound,6),'fail <=',round(fail,8))
# For small n the Bernoulli probability of a hole is the product of the
# failure probabilities of a disjoint family, allowing the diagonal.
small_failure=0.
for n in range(6,1600):
    uncovered=1.
    for a in range(floor(sqrt(n))+1,n//2+1):
        b=n-a
        pa=min(1.,float(C)/sqrt(a))
        pb=min(1.,float(C)/sqrt(b))
        uncovered*=1-pa*(1 if a==b else pb)
    small_failure+=uncovered
print('exact product finite small coverage failure sum',small_failure)
print('total calculated coverage failure',lower_total+small_failure)
expected_window=8
wfail=2**99 * exp(-76*log(76/expected_window)+76-expected_window)
print('window violation upper',wfail)

# Independent actual-integer checks of the finite probability model.
rng=Random(20261201)
for M in (127,511,2047):
    worst_peak=worst_window=worst_holes=0
    for _ in range(12):
        pts=[a for a in range(2,M) if rng.random()<min(1.,float(C)/sqrt(a))]
        r=[0]*M
        for i,a in enumerate(pts):
            for b in pts[i:]:
                n=a+b
                if n>=M:break
                if a*a>n:r[n]+=1
        holes=sum(rr==0 for rr in r[6:])
        w=max(sum(a<=b<a+sqrt(a)+1 for b in pts) for a in pts)
        worst_holes=max(worst_holes,holes)
        worst_window=max(worst_window,w)
        worst_peak=max(worst_peak,max(r))
    print('sample end',M,'trials',12,'max holes/peak/window',worst_holes,worst_peak,worst_window)
