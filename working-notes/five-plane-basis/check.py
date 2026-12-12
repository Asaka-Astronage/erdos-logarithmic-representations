"""Check exponent arithmetic, not the combinatorial proof."""
from fractions import Fraction as Q
d=5;gamma=Q(1,20);beta=gamma/2
print('noncollinear',3*d-4*(d-1),'first',3-d+2*gamma)
for i in (2,3,4):
 s=6-i
 discard=Q(s-1,2)
 threshold=d-i-gamma
 failure=d*(s+1)-2*(i-1)*s+2-(s+1)-threshold*(s+1)
 print('i',i,'s',s,'discard',discard,'threshold',threshold,'failure',failure)
 assert discard<threshold and failure<0
th=beta/12
assert 6*th<beta and gamma>beta
print('weighted error exponent in base 4',6*th-beta)
