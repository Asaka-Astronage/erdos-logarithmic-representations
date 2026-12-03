"""Test the support enclosure, rank injection, and limiting phase moments on log scales."""
import bisect
import json
import math
from random import Random

rng=Random(109701)
for M in (9,16,25,49,81):
    residues=list(range(M))
    rng.shuffle(residues)
    low=[]
    for c in residues:
        low.append(c)
        if len({(x+y)%M for x in low for y in low})==M:
            break
    low.sort()
    points=sorted(set(rng.sample(range(16,501),137)) | {254,255,256,257,258})
    def level(h):
        U=16
        while U*U<=h:
            U*=U
        return U
    lift={c+M*(d+j%(level(d)//16)) for j,c in enumerate(low) for d in points}
    assert len(lift)==len(low)*len(points)
    assert max(lift)<M*(1+17*max(points)/16)
    assert all(any(c%M==a and d<=c//M<=17*d/16 for d in points)
               for c in lift for a in [c%M])
    # All sums must have a top label at least n/(2M*(17/16+1/16)).
    for _ in range(300):
        x,y=rng.choices(tuple(lift),k=2)
        assert any(M*d<=x+y<=2*M*(17*d/16+1) for d in points)
    print(json.dumps(dict(test="full_rank_embedding",M=M,low=len(low),upper=len(points),
                          distinct=len(lift),largest=max(lift),
                          counting_gain=len(lift)/math.sqrt(max(lift))/(len(points)/math.sqrt(max(points))))))

def coord(u,exponent,next_exponent):
    # An explicit asymptotically equivalent schedule; phase can be found without listing its history.
    if next_exponent is None:
        def anchor(j):
            return (exponent*j*math.log(max(2,j)))**(1/(1-exponent))
        a,b=1,2
        while anchor(b)<=u:
            a,b=b,2*b
        while a+1<b:
            mid=(a+b)//2
            if anchor(mid)<=u:a=mid
            else:b=mid
    else:
        delta=exponent/next_exponent
        def anchor(j):
            return ((1-delta)*j)**(1/(1-delta))
        a=max(1,int(u**(1-delta)/(1-delta)))
        while anchor(a+1)<=u:a+=1
        while a>1 and anchor(a)>u:a-=1
    left=anchor(a)
    width=anchor(a+1)-left-left**(1-exponent)
    if not (0<=u-left<width):
        return None
    return u-left,(u-left)/width

for exponents in ((.67,),(.48,.67),(.36,.48,.67)):
    for S in (1e9,1e15,1e24):
        moment=second=mean_scaled=0.
        inside=0
        for j in range(12001):
            u=S*(1+(j+rng.random())/12001)
            z=u
            phases=[]
            for idx,e in enumerate(exponents):
                xy=coord(z,e,exponents[idx+1] if idx+1<len(exponents) else None)
                if xy is None: break
                z,phase=xy
                phases.append(phase)
            if len(phases)<len(exponents):continue
            inside+=1
            product=phases[-1]*math.prod(t**e for t,e in zip(phases[:-1],exponents[1:]))
            moment+=product
            second+=product**2
            mean_scaled+=z/(exponents[0]*u**exponents[0]*math.log(u))
        m=.5*math.prod(1/(1+e) for e in exponents[1:])
        m2=1/3*math.prod(1/(1+2*e) for e in exponents[1:])
        assert inside and abs(moment/inside-m)<.065 and abs(second/inside-m2)<.07
        print(json.dumps(dict(test="phase_moments",exponents=exponents,S=S,samples=12001,
                              kept=inside,mean_product=moment/inside,prediction=m,
                              second=second/inside,second_prediction=m2,
                              mean_normalized_width=mean_scaled/inside)))
