"""Enumerate scalar-free orders and weighted cyclic-gap orbits, including repeats."""
import csv
from math import exp, gcd, isqrt
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent


def factors(n):
    return [d for d in range(2, n + 1) if n % d == 0
            and all(d % i for i in range(2, isqrt(d) + 1))]


class CubicField:
    def __init__(self, p):
        self.p = p
        self.a, self.b = next((a,b) for a in range(p) for b in range(1,p)
                              if all((t**3+a*t+b) % p for t in range(p)))

    def mul(self, x, y):
        i,j,k = x
        u,v,w = y
        s, t = j*w+k*v, k*w
        a,b,p = self.a,self.b,self.p
        return ((i*u-b*s)%p, (i*v+j*u-a*s-b*t)%p, (i*w+j*v+k*u-a*t)%p)

    def power(self, x, n):
        y = (1,0,0)
        while n:
            if n % 2:
                y = self.mul(y, x)
            x = self.mul(x, x)
            n //= 2
        return y

    def subgroup(self, q):
        p = self.p
        primes = factors(q)
        for code in range(p,p**3):
            x = (code%p, code//p%p, code//p**2)
            g = self.power(x, (p**3-1)//q)
            if all(self.power(g, q//r) != (1,0,0) for r in primes):
                break
        h = [(1,0,0)]
        for _ in range(1,q):
            h.append(self.mul(h[-1],g))
        assert len(set(h)) == q and self.mul(h[-1],g) == h[0]
        return np.array(h, dtype=np.int64)

    def keys(self, points, q):
        i,j,k = self.power(tuple((points % self.p).T), q)
        return (k*self.p+j)*self.p+i


def scan(p,q):
    field = CubicField(p)
    h = field.subgroup(q)
    one = h[0]
    # One representative for each cyclic orbit of distinct index triples.
    # (a,b,c) are cyclic gaps. Choose the minimal cyclic rotation.
    assert gcd(q,6) == 1
    xs, ys = [], []
    for a in range(1,q//3+1):
        b = np.arange(a,(q-a)-a+1)
        c = q-a-b
        keep = (c>a) | ((c==a) & (b<=a))
        b = b[keep]
        xs.append(np.full(len(b),a))
        ys.append(a+b)
    i,j = np.concatenate(xs),np.concatenate(ys)
    assert len(i)*6 == (q-1)*(q-2)
    distinct = np.empty(len(i), dtype=np.int64)
    for start in range(0,len(i),32000):
        s = slice(start,start+32000)
        distinct[s] = field.keys(one+h[i[s]]+h[j[s]],q)
    repeats = field.keys(2*one+h,q)
    keys, inverse = np.unique(np.concatenate((repeats,distinct)),return_inverse=True)
    weights = np.full(len(inverse),6,dtype=np.int64)
    weights[:q] = 3
    weights[0] = 1
    counts = np.zeros(len(keys),dtype=np.int64)
    np.add.at(counts,inverse,weights)
    R0 = int(counts[keys==0].sum()) * q
    nz = counts[keys!=0]
    L = (p**3-1)//q
    missing = L-len(nz)
    missing_fixed = p-1-int(np.sum((0<keys)&(keys<p)))
    assert (missing-missing_fixed)%3 == 0
    assert R0 + q*int(nz.sum()) == q**3
    traces = int(np.sum((3*h[:,0]-2*field.a*h[:,2])%p==0))
    if p>3:
        assert R0 == 2*q*traces
    # For small fields independently add all ordered triples and count points.
    if p<=29:
        hist = np.zeros(p**3,dtype=np.int64)
        for x in h:
            v = (h[:,None,:]+h+x)%p
            np.add.at(hist, ((v[:,:,2]*p+v[:,:,1])*p+v[:,:,0]).ravel(),1)
        assert hist[0]==R0 and np.sum(hist[1:]==0)==missing*q
        assert hist[1:].max()==nz.max()
    c = q/p
    return dict(p=p,q=q,ratio=c,cosets=L,missing=missing,fraction=missing/L,
                poisson_fraction=exp(-c**3/6),poisson_count=L*exp(-c**3/6),
                missing_fixed=missing_fixed,R3nz=int(nz.max()),R3zero=R0)


if __name__ == '__main__':
    with (ROOT/'subgroups.csv').open('w') as f:
        writer = None
        for p in range(2,501):
            if any(p % t == 0 for t in range(2,isqrt(p)+1)):
                continue
            for q in range(2*p,5*p+1):
                if (p*p+p+1)%q or gcd(q,p-1)!=1:
                    continue
                row = scan(p,q)
                if writer is None:
                    writer = csv.DictWriter(f,fieldnames=row)
                    writer.writeheader()
                writer.writerow(row)
                f.flush()
