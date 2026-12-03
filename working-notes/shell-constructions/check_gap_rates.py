"""Compare exact square-cell laws, direct enumeration, and the regular-variation normalization."""
import itertools
import json
import math
from collections import Counter
from fractions import Fraction


def small():
    cells = [list(range(j*j, (j+1)**2)) for j in range(1, 4)]
    # One empty choice has the same weight as a single position.
    laws = [[None, *cell] for cell in cells]
    states = math.prod(map(len, laws))
    rep = Counter()
    for points in itertools.product(*laws):
        points = [a for a in points if a is not None]
        sums = Counter(a+b for i,a in enumerate(points) for b in points[i+1:])
        for n,k in sums.items():
            rep[n,0] += 1
            rep[n,1] += k
            rep[n,2] += k*(k-1)
    for n in range(2,31):
        pair_weight = sum(Fraction(1,len(laws[i])*len(laws[j]))
                          for i,A in enumerate(cells) for j,B in enumerate(cells) if i<j
                          for a in A if n-a in B)
        assert Fraction(rep[n,1],states)==pair_weight
        assert Fraction(rep[n,2],states)<=pair_weight*pair_weight
        assert pair_weight-pair_weight**2/2<=Fraction(rep[n,0],states)<=pair_weight
    return dict(model='enumerated',states=states,targets=29)


def model_weight(x,mode):
    u=math.log(3+x)
    f=u**.5 if mode=='log_power' else math.log(math.log(10+x))
    return math.exp(-u/f)


def large(n,mode):
    cells=[model_weight(j*j,mode)/(2*j+1) for j in range(math.isqrt(n)+1)]
    w=[cells[math.isqrt(x)] if x else 0. for x in range(n+1)]
    rho=model_weight(n,mode)
    mu=sum(w[x]*w[n-x] for x in range(1,(n+1)//2) if math.isqrt(x)!=math.isqrt(n-x))
    upper=mu+(w[n//2] if n%2==0 else 0.)
    lower=mu*(1-mu/2)
    assert 0<=lower<=upper
    return dict(model=mode,n=n,expected_size=sum(w),sqrt_rho=math.sqrt(n)*rho,
                distinct_pair_mean=mu,beta_ratio=mu/(math.pi/8*rho*rho),
                target_probability_bounds=[lower,upper])


if __name__=='__main__':
    print(json.dumps(small()),flush=True)
    for n in (1024,4096,16384,65536,262144):
        for mode in ('log_power','iterated_log'):
            print(json.dumps(large(n,mode)),flush=True)
