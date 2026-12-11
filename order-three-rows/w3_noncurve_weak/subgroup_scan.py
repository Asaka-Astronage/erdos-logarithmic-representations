"""Prime-order norm subgroups with 4p <= q <= 6p. One prime per invocation."""
import argparse
from collections import Counter
import csv
from math import isqrt
import sys
from search_rows import Field, encode, np, prime_factors


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def compute(p, q):
    n = p**3 - 1
    f = Field.__new__(Field)
    f.p = p
    f.a, f.b = next((a,b) for a in range(p) for b in range(1,p)
                    if all((t**3+a*t+b) % p for t in range(p)))
    one = (1,0,0)
    factors = prime_factors(n)
    g = next((a,b,0) for b in range(1,p) for a in range(p)
             if all(f.power((a,b,0), n//r) != one for r in factors))
    gen = f.power(g, n//q)
    point = one
    points = []
    for _ in range(q):
        points.append(point)
        point = f.mul(point,gen)
    assert point == one and len(set(points)) == q
    h = np.array(points)
    def keys(values):
        return encode(np.column_stack(f.power(tuple(values.T),q)),p)
    pair = Counter(map(int,keys((h+one) % p)))
    triple = Counter()
    batch = max(1,65000//q)
    for start in range(0,q,batch):
        sums = (h[start:start+batch,None,:] + h + one).reshape(-1,3) % p
        ids, counts = np.unique(keys(sums),return_counts=True)
        triple.update(dict(zip(map(int,ids),map(int,counts))))
    pair[0] *= q
    triple[0] *= q
    zero = triple[0]
    assert q*(sum(triple.values())-zero) + zero == q**3
    max_pair = max(pair.values())
    heavy_pairs = int(pair[0]>6) + q*sum(v!=0 and m>6 for v,m in pair.items())
    total = triple.copy()
    total.update({v:3*m for v,m in pair.items()})
    total.update({1:3,0:1})
    assert q*(sum(total.values())-total[0])+total[0] == (q+1)**3
    # Trace-dual normals are parametrized by nonzero field elements.
    # Multiplication by H permutes points and scalar multiplication rescales offsets.
    assert (p-1) % q != 0 and (p*p+p+1) % q == 0
    normal = one
    plane = plus_plane = 0
    for _ in range((p*p+p+1)//q):
        a,_,c = f.mul(normal,h.T)
        freq = np.bincount((3*a - 2*f.a*c) % p, minlength=p)
        plane = max(plane,int(freq.max()))
        freq[0] += 1
        plus_plane = max(plus_plane,int(freq.max()))
        normal = f.mul(normal,g)
    def misses(count):
        return p**3 - int(count[0] > 0) - q*sum(v!=0 and m>0 for v,m in count.items())
    pair.update({1:2,0:1})
    return dict(p=p,q=q,miss=misses(triple),R_zero=zero,max_R3=max(triple.values()),
                max_R2=max_pair,pair_targets_above_6=heavy_pairs,plane=plane,plus0_miss=misses(total),
                plus0_R3=max(total.values()),plus0_R2=max(pair.values()),plus0_plane=plus_plane)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p",type=int,choices=[13,83,109,251,257,397,449])
    p = parser.parse_args().p
    q, = [q for q in range(4*p,6*p+1) if (p*p+p+1)%q == 0 and prime(q)]
    row = compute(p,q)
    writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator="\n")
    writer.writeheader()
    writer.writerow(row)
