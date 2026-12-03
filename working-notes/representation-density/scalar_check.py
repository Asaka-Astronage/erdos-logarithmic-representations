"""Exact scalar checks for the auxiliary models, equality, and the cubic result."""
from fractions import Fraction as F
from math import comb, factorial
from eta_bound import PL,PU

# log(2) = 2*atanh(1/3).
n=12
loglo=2*sum(F(1,(2*j+1)*3**(2*j+1)) for j in range(n))
loghi=loglo+F(2,(2*n+1)*3**(2*n+1)) / (1-F(1,9))
v=sum(F(16**j,1+256**j) for j in range(1,9))
tail=F(1,15*16**8)
lo=8*loglo/PU*(F(1,2)+4*v)
hi=8*loghi/PL*(F(1,2)+4*(v+tail))
assert F(1351514251,10**9)<lo<hi<F(1351514252,10**9)
print("geometric example C in",lo*10**9//1,"to",-((-hi*10**9)//1),"billionths")

# Coefficient-wise non-Gaussian law with Gaussian four-point moments.
for k in range(81):
    c=[F(comb(2*j,j),4**j) for j in range(k+1)]
    assert sum(c[j]*c[k-j] for j in range(k+1))==1
for v in (F(1,5),F(3,5),F(7,4)):
    p=4*v/(1+4*v)
    assert p/2+(1-p)*(1+2*v)==1
    assert p/4+(1-p)*(1+2*v)**2==1+v
for target in (F(3,2),F(2)):
    levels={2:target/3,4:1-target/2,8:target/6}
    assert sum(levels.values())==1
    assert sum(x*p for x,p in levels.items())==4
    assert sum((x-4)**2*p for x,p in levels.items())==4*target
    assert sum((x-2)*(8-x)*p for x,p in levels.items())==4*(2-target)
assert (2*2**3+8**3)//3==176
assert 2-F(3384,3125)<F(68,71)**2
assert 1-(8-F(3384,3125))**2/48>F(1,313)
for r in (2,4,6,8):
    assert r*r==8*r-12+12*(r==8)-4*(r==4)
    assert r*r==12*r-32+12*(r==2)-4*(r==6)
# cubic cap 23: maximum 24-2*sqrt(108) < 13/4 < (19/10)^2.
assert (24-F(13,4))**2<4*108 and F(13,4)<F(19,10)**2
for r in (6,12,18,24):
    assert r*r==24*r-108+108*(r==24)-36*(r==12)
assert sum(F(4**j,factorial(j)) for j in range(11))>54
assert (F(2,27)-F(1,54))/4==F(1,72)
print("PASS rational scalar checks, both level laws, cubic cap 23, cubic cap 29 density.")
