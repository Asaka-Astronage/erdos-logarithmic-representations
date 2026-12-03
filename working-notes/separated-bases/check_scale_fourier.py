"""Fejer lower bounds for coincident rounded residues and the fourth-moment average."""
from cmath import exp
from collections import Counter
from fractions import Fraction
from itertools import product
from math import pi
from random import Random

rng = Random(66)
inequalities=energies=weights=0
for L in (9,13,21,43):
    X=L*L
    for sample in range(5):
        S=sorted({rng.randrange(1,3*X) for i in range(L)})
        sums=Counter(a+b for a in S for b in S)
        en=sum(c*c for c in sums.values())
        assert en<=max(sums.values())*len(S)**2
        for j in (0,1,X//5,X//2,X-1):
            lam=Fraction(X+j,X)
            bins=Counter(int(lam*a)%L for a in S)
            # Test the entire adjacent half-grid displacement, not just the
            # precise dilation that defines the integer residue packets.
            for h in (Fraction(0),Fraction(1,2*X)):
                kmax=max(2,L//8)
                spectral=0
                for k in range(-kmax+1,kmax):
                    z=sum(exp(2j*pi*float((lam+h)*k*a/L)) for a in S)
                    spectral+=(1-abs(k)/kmax)*abs(z)**2
                # Each pair in one bucket gives normalized distance <2.5/L.
                assert spectral+1e-6>=4/pi**2*kmax*sum(c*c for c in bins.values())
                inequalities+=1
        if L<=13:
            period=2*max(S)+1
            moment=sum(abs(sum(exp(2j*pi*k*a/period) for a in S))**4 for k in range(period))/period
            assert abs(moment-en)<1e-6
            energies+=1
for L in (7,16,27,65,128,500):
    # Density multiplier after the changes of variables lambda -> k*lambda/L.
    for j in range(L):
        v=Fraction(2*j+1,2*L)
        rate=sum(Fraction(L,k) for k in range(1,L//2+1) if k<=v*L<=2*k)
        assert rate<=2*L
        weights+=1
print('rounded class / Fejer comparisons',inequalities,'Parseval equalities',energies,
      'rational density bounds',weights)
