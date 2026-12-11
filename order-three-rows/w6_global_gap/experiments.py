"""Integer experiments, all intervals closed. Run from this directory."""
from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt, log
import numpy as np

LIMIT = 100_000
LEVELS = (10_000, 30_000, LIMIT)


def greedy(cap, seed=(1,), start=2, candidates=None):
    """Scan in increasing order, keeping exact unordered counts including repeats."""
    core = list(seed)
    counts = np.zeros(3 * LIMIT + 1, dtype=np.int16)
    for t in combinations_with_replacement(core, 3):
        counts[sum(t)] += 1
    assert counts.max() <= cap

    def pairs():
        hist = Counter(sum(t) for t in combinations_with_replacement(core, 2))
        return np.array(list(hist), dtype=int), np.array(list(hist.values()), dtype=int)

    offsets, weights = pairs()
    points = np.array(core, dtype=int)
    for x in (range(start, LIMIT + 1) if candidates is None else candidates):
        idx = x + offsets
        if np.any(counts[idx] + weights > cap):
            continue
        counts[idx] += weights
        idx2 = 2*x + points
        if np.any(counts[idx2] >= cap):
            counts[idx] -= weights
            continue
        counts[idx2] += 1
        # 3*x exceeds every previous sum and both increment lists.
        counts[3*x] = 1
        core.append(x)
        points = np.array(core, dtype=int)
        offsets, weights = pairs()
    return core


def factors(n):
    return [p for p in range(2, n+1) if n % p == 0 and
            all(p % d for d in range(2, isqrt(p)+1))]


def bose(p):
    """Discrete logarithms of X+c in F_p[X]/(X^3+uX+v)."""
    M = p**3-1
    u,v = next((u,v) for u in range(p) for v in range(1,p)
               if all((x**3+u*x+v) % p for x in range(p)))

    def mul(x,y):
        a,b,c = x % p, x//p % p, x//(p*p)
        d,e,f = y % p, y//p % p, y//(p*p)
        s, t = b*f+c*e, c*f
        return ((a*d-v*s)%p + p*((a*e+b*d-u*s-v*t)%p) +
                p*p*((a*f+b*e+c*d-u*t)%p))

    def power(x,n):
        z = 1
        while n:
            if n % 2:
                z = mul(z,x)
            x = mul(x,x)
            n //= 2
        return z

    divisors = factors(M)
    gen = next(x for x in range(p,p**3)
               if all(power(x,M//q) != 1 for q in divisors))
    z, row = 1, []
    for j in range(M):
        if p <= z < 2*p:
            row.append(j)
        z = mul(z,gen)
    assert len(row) == p and z == 1
    residues = {(a+b+c)%M for a,b,c in combinations_with_replacement(row,3)}
    assert len(residues) == p*(p+1)*(p+2)//6
    return row


def stats(label,core,N):
    pts = sorted(x for x in set(core) if 1 <= x <= N)
    r = np.zeros(N+1,dtype=int)
    # Store largest possible minimum summand of a witness at each sum.
    best = np.zeros(N+1,dtype=int)
    for a,b,c in combinations_with_replacement(pts,3):
        s = a+b+c
        if s <= N:
            r[s] += 1 if a == c else 3 if a == b or b == c else 6
            best[s] = max(best[s],a)
    lo = (N+1)//2
    def gap(hits):
        return int(np.diff(np.r_[lo-1, hits, N+1]).max()-1)
    sums = np.arange(lo,N+1)
    hits = sums[r[lo:] > 0]
    # Exact balanced backward test for each target, including a possible
    # witness below the left end. A sum s expires at target 10*best[s].
    import heapq
    heap = []
    distance = []
    for n in range(1,N+1):
        if best[n]:
            heapq.heappush(heap,(-n,10*best[n]))
        while heap and heap[0][1] < n:
            heapq.heappop(heap)
        if n >= lo:
            distance.append(n+heap[0][0] if heap else np.inf)
    G = gap(hits)
    print(label,N,len(pts),len(sums)-len(hits),G,round(G/log(N),2),
          max(distance),r[lo:].max(),sep=',')


def main():
    print('core,N,size,holes,clipped_gap,gap/logN,backward_bal10,ordered_peak')
    for cap in (1,2,6):
        core = greedy(cap)
        for N in LEVELS:
            stats(f'greedy{cap}',core,N)
    for p in (11,23,37,47):
        row = bose(p)
        M = p**3-1
        stats(f'BC{p}',[1+x for x in row],M)
        stats(f'BC{p}_shift17',[1+(x+t)%M for x in row for t in (0,17)],M)
    row = bose(11)
    for N in LEVELS:
        if N == LEVELS[0]:
            hybrid = greedy(2,seed=[1+x for x in row],start=11**3)
        stats('BC11_greedy2',hybrid,N)
    primes = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
    stitched = [1]
    for k in range(3,17):
        M = 2**k
        p = max(p for p in primes if p**3-1 <= M)
        stitched.extend(M+x for x in bose(p))
    for N in LEVELS:
        stats('BC_dyadic',stitched,N)


if __name__ == '__main__':
    main()
