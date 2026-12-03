"""Stress the defect lemma on rotated tiles and the exact coefficient flip estimate."""
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import argparse
import json
import random


def one_tile(rng):
    # Lift a cyclic exact factorization. Independently choose a lift in each
    # residue of one factor, putting every high digit on the opposite side.
    p,q,m=[0],[0],1
    for _ in range(rng.randrange(1,5)):
        k=rng.randrange(2,7)
        if rng.randrange(2):
            p,q=q,p
        p=[x+m*rng.randrange(k) for x in p]
        q=[x+m*j for x in q for j in range(k)]
        m*=k
    unit=rng.randrange(m)
    while gcd(unit,m)!=1:
        unit=rng.randrange(m)
    a,b=(rng.randrange(m) for _ in range(2))
    return m,[(unit*x+a)%m for x in p],[(unit*y+b)%m for y in q]


def cyclic_case(m,p,q):
    sums=Counter(x+y for x in p for y in q)
    assert sorted(z%m for z in sums)==list(range(m)) and max(sums.values())==1
    holes={r for r in range(m) if not sums[r]}
    assert set(sums)==(set(range(m))-holes)|{m+h for h in holes}
    coeff=Counter({0:1})
    for h in holes:
        coeff[h]-=1
        coeff[h+1]+=1
    total=0
    for i in range(2*m):
        total+=coeff[i]-coeff[i-m]
        assert total==sums[i]
    s=max(holes,default=-1)+1
    caps=[max(Counter(x+y for x,y in combinations_with_replacement(side,2)).values()) for side in (p,q)]
    assert m<=4*caps[0]*caps[1]*3**s
    return s


def flip_case(rng):
    # alpha=(a+bi)/k. Compute k*U and k*W on Gaussian integers.
    a,b=rng.randint(-9,9),rng.randint(-9,9)
    k=rng.randint(1,10)
    weights=[(0,0)]+[(rng.randint(-15,15),rng.randint(-15,15)) for _ in range(rng.randint(1,20))]+[(0,0)]
    u=w=0
    for (x,y),(p,q) in zip(weights,weights[1:]):
        u=max(u,(k*x-a*p+b*q)**2+(k*y-b*p-a*q)**2)
        w=max(w,(k*p-a*x-b*y)**2+(k*q-a*y+b*x)**2)
    assert w<=9*u
    if a*a+b*b==k*k: assert u==w
    return (a==b==0, a*a+b*b==k*k)


def run(samples):
    rng=random.Random(20261129)
    zero=unit=missing_zero=perfect=0
    largest=0
    for _ in range(samples):
        m,p,q=one_tile(rng)
        s=cyclic_case(m,p,q)
        missing_zero+=(0 not in p or 0 not in q)
        perfect+=(s==0)
        largest=max(largest,m)
        a,b=flip_case(rng)
        zero+=a
        unit+=b
    result=dict(samples=samples,seed=20261129,max_M=largest,at_least_one_missing_zero=missing_zero,
                no_holes=perfect,zero_root_tests=zero,unit_root_tests=unit)
    Path('evidence/defect_stress.json').write_text(json.dumps(result)+'\n')
    print(result)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--samples',type=int,default=12000)
    run(p.parse_args().samples)
