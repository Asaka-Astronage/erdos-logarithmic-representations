"""Independent exact checks of Wave 3. No imports from the research checkout."""
from pathlib import Path
from itertools import product
from math import isqrt
from random import Random
import csv
import numpy as np

SOURCE = Path(__file__).resolve().parent.parent / "w3_noncurve_weak"


def digits(x, p):
    x = np.asarray(x)
    return np.stack((x % p, x // p % p, x // (p*p)), axis=-1)


def encode(x, p):
    return (x % p) @ np.array([1, p, p*p])


def table(points, p, vector):
    """Convolve by enumerating sorted triples, segmented by their largest index."""
    points = np.array(sorted(set(points)), dtype=np.int64)
    size = len(points)
    n = p**3
    vals = digits(points, p) if vector else points
    bins = (lambda x: encode(x, p)) if vector else (lambda x: x % n)
    # j then i order, so all pairs i<=j<=k are one initial segment.
    j, i = np.tril_indices(size)
    sums = vals[i] + vals[j]
    pair = np.zeros(n, dtype=np.int64)
    triple = pair.copy()
    np.add.at(pair, bins(sums), 1 + (i != j).astype(int))
    for k in range(size):
        cut = (k+1)*(k+2)//2
        # Distinct gives six, one equality gives three, all equal gives one.
        equalities = (i[:cut] == j[:cut]).astype(int) + (j[:cut] == k)
        weights = np.choose(equalities, (6, 3, 1))
        np.add.at(triple, bins(sums[:cut] + vals[k]), weights)
    assert pair.sum() == size**2 and triple.sum() == size**3
    return pair, triple


def incidence(points, p):
    coords = digits(sorted(set(points)), p)
    best = 0
    # Normalize the last nonzero coefficient to 1.
    normals = [(1,0,0)] + [(a,1,0) for a in range(p)]
    normals.extend((a,b,1) for a,b in product(range(p), repeat=2))
    for v in normals:
        best = max(best, int(np.bincount(coords @ v % p).max()))
    inv = np.array([0] + [pow(i, -1, p) for i in range(1,p)])
    line = 1
    for x in coords:
        diff = (coords-x) % p
        diff = diff[diff.any(axis=1)]
        j = (diff != 0).argmax(axis=1)
        directions = diff * inv[diff[np.arange(len(j)),j],None]
        _, counts = np.unique(encode(directions,p), return_counts=True)
        line = max(line, 1+int(counts.max()))
    return best, line


def factors(n):
    divisors = []
    for q in range(2,isqrt(n)+1):
        if n % q == 0:
            divisors.append(q)
            while n % q == 0:
                n //= q
    if n > 1:
        divisors.append(n)
    return divisors


class Field:
    """Schoolbook polynomial multiplication and long division by a monic cubic."""
    def __init__(self,p):
        self.p = p
        self.a, self.b = next((a,b) for a in range(p) for b in range(1,p)
                              if all((t**3+a*t+b)%p for t in range(p)))
        self.one = (1,0,0)
        n = p**3-1
        tests = [n//q for q in factors(n)]
        self.g = next((a,b,0) for b in range(1,p) for a in range(p)
                      if all(self.power((a,b,0),e) != self.one for e in tests))

    def mul(self,x,y):
        c = [0]*5
        for i in range(3):
            for j in range(3):
                c[i+j] += x[i]*y[j]
        for k in (4,3):
            c[k-3] -= self.b*c[k]
            c[k-2] -= self.a*c[k]
        return tuple(t%self.p for t in c[:3])

    def power(self,x,e):
        y = self.one
        for bit in bin(e)[2:]:
            y = self.mul(y,y)
            if bit == '1':
                y = self.mul(y,x)
        return y

    def orbit(self,q):
        step = self.power(self.g,(self.p**3-1)//q)
        x = self.one
        for _ in range(q):
            yield x
            x = self.mul(x,step)
        assert x == self.one


def stats(points, p, vector):
    pair, triple = table(points,p,vector)
    return (len(set(points)), int((triple==0).sum()), int(pair.max()), int(triple.max()))


def repair(row, p, vector, rng):
    row = set(row)
    while True:
        pair, triple = table(row,p,vector)
        holes = np.flatnonzero(triple==0)
        if len(holes)==0:
            return row
        pool = np.flatnonzero(pair)
        sample = rng.sample(pool.tolist(),min(len(pool),20))
        def subtract(x,y):
            if vector:
                return encode(digits(x,p)-digits(y,p),p)
            return (x-y)%p**3
        candidates = subtract(holes[0],np.array(sample))
        chosen = max(candidates,key=lambda x: np.count_nonzero(pair[subtract(holes,x)]))
        assert chosen not in row
        row.add(int(chosen))


def small(p, certified):
    n = p**3
    f = Field(p)
    base = [e for e,x in enumerate(f.orbit(n-1)) if x[1:] == (1,0)]
    assert len(base)==p
    t = np.arange(p)
    axes = [t, p*t, p*p*t]
    families = dict(digits=set(np.concatenate(axes)),
                    triangular_raw=set(np.concatenate([t+p*t*t+p*p*t**3,p*t+p*p*t*t,p*p*t])%n))
    twisted = []
    for axis in axes:
        x,y,z = digits(axis,p).T
        x=(x+z*z)%p
        y=(y+x*x)%p
        z=(z+y*y)%p
        x=(x+z*z)%p
        twisted.extend(x+p*y+p*p*z)
    families["four_shears"] = set(twisted)
    raw = digits((t+p*t*t+p*p*t**3)%n,p)
    families["rotated_carries"] = {v for k in range(3) for v in encode(np.roll(raw,k,axis=1),p)}
    families["BC"] = set(base)
    rng = Random(70302+p)
    shifts = [0]+rng.sample(range(1,n),5)
    for k in range(3,7):
        families[f"BC_{k}_translates"] = {(a+s)%n for a in base for s in shifts[:k]}
    units = [x for x in range(1,n) if x%p]
    maps = [(rng.choice(units),rng.randrange(n)) for _ in range(3)]
    seed = {(u*a+s)%n for u,s in maps for a in base}
    families["BC_3_units"] = seed
    mid = repair(seed,p,False,rng)
    families["BC_3_units_repair"] = mid
    with (SOURCE/f"counts_{p}.csv").open() as handle:
        for ref in csv.DictReader(handle):
            name = ref["family"]
            row = families[name]
            metrics = stats(row,p,False) + (incidence(row,p)[0],)
            assert metrics == tuple(int(ref[k]) for k in ("size","misses","max_R2","max_R3","max_plane")), name
            if name=="BC_6_translates":
                print("six",p,*metrics,"shifts",shifts)
    before = stats(mid,p,True)
    final = repair(mid,p,True,Random(9302+p))
    assert sorted(final)==certified
    cp, vp, geo = stats(final,p,False), stats(final,p,True), incidence(final,p)
    with (SOURCE/f"dual_{p}.csv").open() as handle:
        ref = next(csv.DictReader(handle))
    test = (before[1],len(final-mid),*cp[:1],cp[3],cp[2],vp[1],vp[3],vp[2],*geo)
    assert test == tuple(int(ref[k]) for k in ("initial_field_misses","field_additions","size","cyclic_R3",
                     "cyclic_R2","field_misses","field_R3","field_R2","max_plane","max_line"))
    assert cp[1]==0
    print("dual",p,"cyclic_add/vector_holes/vector_add",len(mid-seed),before[1],len(final-mid),
          "cyclic(size,holes,R2,R3)",cp,"vector",vp,"(plane,line)",geo)


def subgroup109():
    p, q = 109, 571
    f = Field(p)
    h = set(encode(np.array(list(f.orbit(q))),p))
    assert len(h)==q and 0 not in h
    for augmented in (False,True):
        row = h | {0} if augmented else h
        pair,triple = table(row,p,True)
        metrics = (len(row),int((triple==0).sum()),int(pair.max()),int(triple.max()),
                   int(triple[0]),*incidence(row,p))
        assert metrics[:6] == ((572,0,6,267,1,19) if augmented else (571,1,6,267,0,19))
        if augmented:
            assert metrics[6]==3
        print("subgroup109(size,holes,R2,R3,R3zero,plane,line)",metrics)


if __name__=="__main__":
    for record in (SOURCE/"witnesses.txt").read_text().splitlines():
        p,*witness = map(int,record.split())
        small(p,witness)
    subgroup109()
    print("PASS: all five construction histories and point lists, five six-copy rows, raw and augmented subgroup.")
