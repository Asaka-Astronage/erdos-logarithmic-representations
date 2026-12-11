"""Additional projective rows, moment-curve lifts and adaptive thinning checks."""
from itertools import combinations_with_replacement
from math import gamma
import numpy as np
from experiments import factors, stats, greedy


def singer(p, d):
    # Modulus X^d+uX+v. A reducible quartic without a root has a quadratic factor.
    def irreducible(u,v):
        if any((x**d+u*x+v)%p == 0 for x in range(p)):
            return False
        if d == 4:
            for a in range(p):
                for b in range(p):
                    # Remainder of X^4 modulo X^2+aX+b.
                    if (2*a*b-a**3+u)%p == (b*b-a*a*b+v)%p == 0:
                        return False
        return True

    u,v = next((u,v) for u in range(p) for v in range(1,p) if irreducible(u,v))
    M = (p**d-1)//(p-1)
    one = (1,)+(0,)*(d-1)

    def mul(x,y):
        z = [0]*(2*d-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                z[i+j] += a*b
        for k in range(2*d-2,d-1,-1):
            z[k-d] -= v*z[k]
            z[k-d+1] -= u*z[k]
        return tuple(t%p for t in z[:d])

    def power(x,n):
        z = one
        while n:
            if n%2:
                z = mul(z,x)
            x = mul(x,x)
            n //= 2
        return z

    primes = factors(M)
    for code in range(p,p**d):
        g = tuple((code//p**i)%p for i in range(d))
        if all(any(power(g,M//q)[1:]) for q in primes):
            break
    z, row = one, []
    for j in range(M):
        if not any(z[2:]):
            row.append(j)
        z = mul(z,g)
    assert len(row) == p+1 and not any(z[1:])
    sums = [sum(t)%M for t in combinations_with_replacement(row,d-1)]
    assert len(sums) == len(set(sums))
    return M,[x+1 for x in row]


def main():
    print('core,N,size,holes,clipped_gap,gap/logN,backward_bal10,ordered_peak')
    for p,d in ((97,3),(23,4),(47,4)):
        M,row = singer(p,d)
        stats(f'Singer_p{p}_h{d-1}',row,M)
    for p in (23,47):
        pts = [1+t+p*(t*t%p)+p*p*(t**3%p) for t in range(p)]
        stats(f'moment{p}',pts,p**3)
    N = 100_000
    x = np.arange(1,N+1)
    base = (6/gamma(1/3)**3)**(1/3)
    for alpha in (0,0.5):
        prob = np.minimum(0.99,base*x**(-2/3)*np.log(2*x)**(alpha/3))
        for seed in range(1,9):
            parent = x[np.random.default_rng(seed).random(N) < prob].tolist()
            stats(f'parent_{alpha}_{seed}',parent,N)
            for cap in (1,2,6):
                pts = greedy(cap, seed=(), candidates=parent)
                stats(f'prune{cap}_{alpha}_{seed}',pts,N)


if __name__ == '__main__':
    main()
