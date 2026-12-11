"""Exact counts by adding pair histograms restricted to their support."""
import csv
import sys
from itertools import combinations_with_replacement
from pathlib import Path
from random import Random
from math import comb, isqrt
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "w3_noncurve_weak"))
from search_rows import Field, digits, encode, line_max, np, plane_max, prime_factors


def base(p):
    n = p**3 - 1
    f = Field.__new__(Field)
    f.p = p
    f.a, f.b = next((a,b) for a in range(p) for b in range(1,p)
                    if all((x**3+a*x+b)%p for x in range(p)))
    one = (1,0,0)
    factors = prime_factors(n)
    g = next((a,b,0) for b in range(1,p) for a in range(p)
             if all(f.power((a,b,0),n//l)!=one for l in factors))
    step = isqrt(n)+1
    table = {}
    x = one
    for i in range(step):
        table[x] = i
        x = f.mul(x,g)
    back = f.power(g,n-step)
    logs = []
    for t in range(p):
        x = (t,1,0)
        for j in range(step):
            if x in table:
                e = (j*step + table[x])%n
                assert f.power(g,e)==(t,1,0)
                logs.append(e)
                break
            x = f.mul(x,back)
        else:
            raise AssertionError("log missing")
    return np.array(logs)


def counts(b,p,n,vector):
    d = digits(b,p)
    if vector:
        sums = encode((d[:,None,:]+d).reshape(-1,3),p)
    else:
        sums = ((b[:,None]+b)%n).ravel()
    pair = np.bincount(sums,minlength=n)
    support = np.flatnonzero(pair)
    weights = pair[support]
    trip = np.zeros(n,dtype=np.int32)
    sd = digits(support,p) if vector else None
    for x,point in zip(b,d):
        idx = encode(sd+point,p) if vector else (support+x)%n
        trip[idx] += weights
    assert trip.sum()==len(b)**3 and pair.sum()==len(b)**2
    return trip,int(pair.max())


def main():
    writer = csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow("p k law size distinct_labels holes fraction R3 R2 plane line shifts".split())
    for p in [11,17,23,31,41,59,79,101,127]:
        n = p**3
        b = base(p)
        shifts = [0] + Random(70302+p).sample(range(1,n),5)
        for k in [1,2,3,4,6]:
            ts = shifts[:k]
            for law,mod in [('native',n-1),('cyclic',n),('vector',n)]:
                row = np.unique((b[:,None]+ts)%mod)
                trip,r2 = counts(row,p,mod,law=='vector')
                m = len({sum(t)%mod for t in combinations_with_replacement(ts,3)})
                if law=='native':
                    if k==1:
                        support = trip>0
                        assert support.sum()==comb(p+2,3) and trip.max()==6
                    expected = np.zeros(mod,dtype=bool)
                    for t in combinations_with_replacement(ts,3):
                        expected |= np.roll(support,sum(t)%mod)
                    assert np.array_equal(expected,trip>0)
                if law!='vector':
                    pts = digits(row,p)
                    plane,line = plane_max(pts,p),line_max(pts,p)
                holes = int((trip==0).sum())
                writer.writerow([p,k,law,len(row),m,holes,holes/mod,trip.max(),r2,
                                 plane,line,' '.join(map(str,ts))])
                sys.stdout.flush()


if __name__=='__main__':
    main()
