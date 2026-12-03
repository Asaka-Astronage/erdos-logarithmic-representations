"""Check the clean-block argument and neutral degree bound for odd prime powers."""
from math import gcd
from cyclotomic_repair import phi
from run_cyclotomic_census import surviving_addresses
from itertools import combinations
cases=groups=0
# Small exact degree checks. For larger powers test every possible harmonic
# neutral divisor (the list does not depend on the hole position).
from cyclotomic_repair import divisors,possible_external
for p in (5,7,11,13):
    for a in (2,3,4):
        m=p**a
        for j in range(1,a):
            g=p**(a+j)
            for t in range(1,min(m*m//g,501)):
                if gcd(t,p)!=1:continue
                delta=g*t
                ext=[n for n in divisors(6*t) if n>1 and (m*m-1)%n==0 and
                     (delta%n in (n//6,5*n//6) and n%6==0)]
                assert all((6*t)%n==0 and t%(n//6)==0 and gcd(t//(n//6),6)==1 for n in ext)
                assert sum(phi(n) for n in ext)<=2*t
                for k in range(a,a+j):
                    W=p**k
                    assert W-1+sum(phi(n) for n in ext)<2*W
                    assert (p-2)*W>=2*W
                cases+=1
for w in range(2,11):
    for p in (5,7):
        for blocks in range(2,8):
            for start in range(blocks):
                for length in range(1,blocks-start+1):
                    if length==blocks:continue
                    for r in range(w):
                        baseline={j*p*w+i for j in range(blocks) for i in range(w)}
                        h=start*p*w+r
                        expected=set(baseline)
                        for i in range(length):
                            expected.remove(h+i*p*w)
                            expected.add(h+w+i*p*w)
                        assert any(all(j*p*w+i in expected for i in range(w)) and
                                   all(j*p*w+w+i not in expected for i in range(w))
                                   for j in range(blocks))
                        assert min((j+1)*p*w-max(x for x in expected if j*p*w<=x<(j+1)*p*w)
                                   for j in range(blocks-1))>2*w
                        groups+=1
print('Prime-power defect displacements checked',cases)
print('Shifted regular blocks with an unchanged block',groups)
