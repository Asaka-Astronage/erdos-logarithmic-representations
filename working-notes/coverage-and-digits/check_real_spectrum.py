"""Finite circle version of the band-limited integer weight and the entropy bound."""
from cmath import exp
from itertools import product
from math import pi,log,cos,prod
from random import Random
from collections import Counter
import json
rng=Random(400251)
for X,M,L,harm in ((20,2053,11,(140,49,14)),(28,4093,13,(431,107,23,9)),
                   (36,8191,21,(1473,392,84,25)),(60,8191,13,(1024,227,45,14))):
    ds=[abs(sum(a*b for a,b in zip(harm,s)))%M for s in product((-1,0,1),repeat=len(harm)) if any(s)]
    mindist=min(min(d,M-d) for d in ds)
    if mindist<L:
        # retain the maximal initial dissociated part
        harm=harm[:-1]
    ds=[sum(a*b for a,b in zip(harm,s))%M for s in product((-1,0,1),repeat=len(harm)) if any(s)]
    assert min(min(d,M-d) for d in ds)>=L
    W=[abs(sum(exp(2j*pi*d*j/M) for j in range(L)))**2/(L*M) for d in range(M)]
    assert abs(sum(W)-1)<1e-8
    B=[a for a in range(X+1) if ((a%7)<=2 or a%11==0)]
    qry=Counter((a-b)%M for a in B for b in B)
    Q={d:k/len(B)**2 for d,k in qry.items()}
    D=sum(v*log(v/W[d]) for d,v in Q.items())
    co=[abs(sum(exp(2j*pi*h*a/M) for a in B)/len(B))**2 for h in harm]
    EG=sum(w*prod(1+c*cos(2*pi*h*d/M)/2 for c,h in zip(co,harm)) for d,w in enumerate(W))
    assert abs(EG-1)<1e-9 and sum(c*c for c in co)<=4*D+1e-10
    print(json.dumps(dict(test="positive_bandlimited_weight",X=X,M=M,band=L,harmonics=harm,
                          min_signed_distance=min(min(d,M-d) for d in ds),normalization=EG,
                          entropy=D,fourth_sum=sum(c*c for c in co))))
