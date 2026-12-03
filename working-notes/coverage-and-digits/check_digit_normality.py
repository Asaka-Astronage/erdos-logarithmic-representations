"""Directly test entropy, signed integer energy, and predictable character factors."""
from cmath import exp
from collections import Counter
from itertools import combinations
from math import log,pi,prod
from random import Random
import json
rng=Random(777843)

def audit(b,k,B,hs):
    M=b**k;m=len(B)
    F=Counter((x-y)%M for x in B for y in B)
    sums=Counter(x+y for x in B for y in B)
    Q={x:f/m**2 for x,f in F.items()}
    D=sum(f*log(f*M) for f in Q.values())
    assert D<=log(2*max(sums.values())*M/m**2)+1e-8
    ratios=[]
    for h in hs:
        h0=h
        skip=0
        while h0%b==0:
            h0//=b;skip+=1
        coeffs=[(i,abs(sum(exp(2j*pi*h0*x/b**i) for x in B)/m)**2) for i in range(1,k-skip+1)]
        fourth=sum(a*a for i,a in coeffs)
        assert fourth<=4*D+1e-7
        if M<=130:
            G=[prod(1+a/2*exp(2j*pi*h0*z/b**i).real for i,a in coeffs) for z in range(M)]
            assert abs(sum(G)/M-1)<1e-7
            lg=sum(q*log(G[z]) for z,q in Q.items())
            assert fourth/4-1e-7<=lg<=D+1e-7
        ratios.append(fourth/(1+D))
    return max(ratios)

for b,k in ((2,3),(3,2)):
    M=b**k
    maximum=0
    for mask in range(1,1<<M):
        B=[x for x in range(M) if mask>>x&1]
        maximum=max(maximum,audit(b,k,B,(1,2,3,6,8,11)))
    print(json.dumps(dict(test="every_nonempty_subset",base=b,digits=k,
                          sets=(1<<M)-1,max_fourth_over_one_plus_entropy=maximum)))
for b,k in ((2,6),(3,4),(5,3),(4,5),(2,12),(3,8)):
    M=b**k
    mx=0
    for rep in range(16):
        candidates=list(range(M))
        if rep%3:
            digit=rng.randrange(b)
            counts={a:sum((a//b**i)%b==digit for i in range(k)) for a in candidates}
            candidates=[a for a in candidates if counts[a]>=k/b+(rep%3-1)]
        selected=rng.sample(candidates,min(len(candidates),max(2,int(M**.5))))
        mx=max(mx,audit(b,k,selected,(1,2,3,6,b**2,17)))
    print(json.dumps(dict(test="word_biased_inputs",base=b,digits=k,sets=16,
                          max_fourth_over_one_plus_entropy=mx)))
