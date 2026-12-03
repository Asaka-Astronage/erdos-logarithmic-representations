"""Numerical constants in the six-shell proof and an independent finite correction test."""
from math import asin, ceil, exp, log, pi, sqrt
from random import Random
from itertools import combinations

M = 2**150
H0 = 4*2**64
C = sqrt(120/pi)
Z6, Z7 = 2e-5, .006
mean = 60
prob = 0
for j in range(1,8):
    s = 2**(2**j)
    end = min(s*s,M)
    threshold = 1 + ceil(76*(1+log(s))**.25)
    t = threshold - (1 if j<=5 else 2)
    theta = log(t/mean)
    rate = t*theta-t+mean
    z = Z6 if j==6 else Z7 if j==7 else 0
    tilt = exp(2*theta)
    mix = 70*z*(tilt-1)
    new = 4.5*z*z*tilt*(exp(3*theta)-1)
    fail = exp(log(end)-rate+mix+new)
    prob += fail
    print('shell',j,'upper log2',round(log(end,2)),'threshold',threshold,
          'rate,mix,new',*(round(x,8) for x in (rate,mix,new)),'failure',format(fail,'.8g'))
print('all upper',prob)
for tag,m,z in [('six',4*2**128,Z6),('seven',M,Z7)]:
    print(tag,'weighted holes fail',2*sqrt(m)*exp(-59.99)/z)
wtheta=log(76/6.2)
wf=exp(log(M)-76*wtheta+6.2*(exp(wtheta)-1)+5*Z7*(exp(2*wtheta)-1))
print('large window failure',wf)
print('small starts window failure',2**32 * exp(-76*log(76/8)+76-8))
p=1600*exp(-12)
for low,high in ((1600,2**16),(2**16,2**32),(2**32,H0+1),(H0,M)):
    m=C*C*(pi/2-2*asin(sqrt((sqrt(low)+1)/low))-3/low)
    fail=(high-low)*exp(-m)
    print('core hole mean >=',round(m,7),'range',low,high)
    if low<H0:p+=fail
print('core pre-absorption coverage failure',p)
print('window bound including small starts',wf+2**32*exp(-76*log(76/8)+76-8))

# Small models with deliberately many holes. Check the correction's maximum-
# matching inequality against all maximal disjoint choices on the hole labels.
def matching(edges):
    if not edges:return 0
    i,j=edges[0]
    return max(matching(edges[1:]),1+matching([e for e in edges[1:] if i not in e and j not in e]))
rng=Random(706384)
fixed=targets=0
for run in range(48):
    limit=rng.randrange(45,80)
    base={a for a in range(2,limit) if rng.random()<.23}
    hs=[n for n in range(17,limit) if not any(a*a>n and (n-a)**2>n and n-a in base for a in base)]
    rng.shuffle(hs)
    hs=sorted(hs[:6])
    parts=[]
    for h in hs:
        u=rng.randrange((h+3)//4,3*h//4+1)
        parts.append((u,h-u))
    extended=base.union(*(set(z) for z in parts))
    for h,(u,v) in zip(hs,parts):
        assert u+v==h and min(u,v)**2>h
        fixed+=1
    for s in range(0,2*limit):
        core=sum(a<s-a and s-a in base for a in base)
        mixed=sum(sum(s-x in base for x in xy) for xy in parts)
        edges=[(i,j) for i,j in combinations(range(len(parts)),2)
               if any(u+v==s for u in parts[i] for v in parts[j])]
        ordinary=sum(a<=s-a and s-a in extended for a in extended)
        assert ordinary<=core+2+mixed+3*matching(edges)
        targets+=1
print('finite completions',48,'ordinary targets',targets,'balanced repairs',fixed)
