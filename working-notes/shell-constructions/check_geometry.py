"""Certify vertex avoidance and test lifting, Fourier and projection claims."""
import json
import math
import random
from collections import Counter
from check_singer import Field, singer_orbit, mat_apply, convol, max_window


class Cubic:
    def __init__(self, f, abc, p):
        self.f, self.q, self.abc = f, f.q, abc
        self.minus = [next(y for y in range(f.q) if f.add[x][y] == 0)
                      for x in range(f.q)]

    def pack(self, x):
        return x[0]+self.q*(x[1]+self.q*x[2])

    def unpack(self, x):
        return (x % self.q, x//self.q % self.q, x//(self.q*self.q))

    def add(self, a, b):
        return self.pack([self.f.add[x][y] for x,y in zip(self.unpack(a),self.unpack(b))])

    def neg(self, a):
        return self.pack([self.minus[x] for x in self.unpack(a)])

    def mul(self, a, b):
        if not a or not b:
            return 0
        f = self.f
        u, v = self.unpack(a), self.unpack(b)
        w = [0]*5
        for i,x in enumerate(u):
            for j,y in enumerate(v):
                w[i+j] = f.add[w[i+j]][f.mul[x][y]]
        for k in (4,3):
            for i,x in enumerate(self.abc):
                w[k-3+i] = f.add[w[k-3+i]][f.mul[x][w[k]]]
        return self.pack(w[:3])

    def pow(self, a, k):
        r = 1
        while k:
            if k % 2:
                r=self.mul(a,r)
            a=self.mul(a,a)
            k//=2
        return r

    def gcd_deg(self, a, b):
        def trim(x):
            while x and not x[-1]:
                x.pop()
            return x
        a, b = trim(a[:]), trim(b[:])
        while b:
            lead_inv=self.pow(b[-1], self.q**3-2)
            while len(a)>=len(b):
                scale=self.neg(self.mul(a[-1],lead_inv))
                offset=len(a)-len(b)
                for i,x in enumerate(b):
                    a[i+offset]=self.add(a[i+offset],self.mul(scale,x))
                trim(a)
            a,b=b,a
        return len(a)-1


def good_rows(e, p, mat):
    a,b,c=(e.pack(col) for col in zip(*mat))
    p0=[0]*(p*p)
    p0[0],p0[p-1],p0[p*p-1]=a,b,c
    p1=[0]*(p*p+1)
    p1[0],p1[1],p1[p],p1[-1]=c,a,b,c
    return [e.gcd_deg(s,[e.pow(x,e.q) for x in s]) for s in (p0,p1)]


def make(p,d,seed):
    q=p**d
    f=Field(p,d)
    points,abc=singer_orbit(f,seed)
    e=Cubic(f,abc,p)
    rng=random.Random(seed+1)
    attempts=0
    while True:
        attempts+=1
        mat=tuple(tuple(rng.randrange(q) for _ in range(3)) for _ in range(3))
        if not all(any(mat_apply(f,mat,z)) for z in points):
            continue
        g=good_rows(e,p,mat)
        if g==[0,0]:
            break
    m=q*q+q+1
    u={-j % m for z,j in points.items() if z[2]==0}
    b={f.project((x,f.power(x,p),f.add[f.power(x,p*p)][t]))
       for x in range(q) for t in range(p) if x or t}
    v={points[f.project(mat_apply(f,mat,z))] for z in b}
    return m,u,v,dict(p=p,d=d,seed=seed,cubic=abc,matrix=mat,draws=attempts,gcd_deg=g)


def validate_spectrum(u,v,m,p,q):
    # The exact counts are checked separately. Floating transforms only inspect spectra.
    import numpy as np
    def spectrum(s):
        a=np.zeros(m)
        a[list(s)]=1
        return np.abs(np.fft.fft(a)[1:])
    su,sv=spectrum(u),spectrum(v)
    assert float(np.max(np.abs(su-math.sqrt(q)))) < 1e-7
    assert float(max(sv))<=(6*p*p+1)*math.sqrt(q)
    h=math.isqrt(math.isqrt(m**3))
    rng=random.Random(51511+m)
    units=[a for a in range(1,m) if math.gcd(a,m)==1]
    chosen=units if q<=32 else rng.sample(units,min(32,len(units)))
    occ=max(max_window({(a*w)%m for w in u|v},h,m) for a in chosen)
    return dict(max_fourier_v=float(max(sv)),max_flat_error=float(np.max(np.abs(su-math.sqrt(q)))),
                length=h,units_tested=len(chosen),max_union_in_interval=occ)


def lift(t,m):
    return {x+m*((y+x)%m) for x in t for y in t}


def validate_lift(u,v,m):
    a,b=lift(u,m),lift(v,m)
    assert len(a)==len(u)**2 and len(b)==len(v)**2
    r=[max(convol(x,y,m*m)) for x,y in ((a,a),(a,b),(b,b))]
    uv=convol(a,b,m*m)
    assert min(uv)>=1
    for peak,(x,y) in zip(r,((u,u),(u,v),(v,v))):
        assert peak<=max(convol(x,y,m))**2
    windows=[max_window(x,m,m*m) for x in (a,b)]
    for x,w in zip((u,v),windows):
        assert w<=2*max(convol(x,x,m))
    return dict(modulus=m*m,sizes=[len(a),len(b)],peaks=r,windows=windows)


if __name__=="__main__":
    for p,d in [(2,3),(2,5),(2,7),(3,3),(3,4),(5,3),(7,2)]:
        m,u,v,row=make(p,d,301130)
        q=p**d
        uv=convol(u,v,m)
        hist=Counter(uv)
        assert hist[p*p+p+1]*(p-1)**2*p**3*(p+1)==(q-p)*(q-p*p)
        row["spectrum"]=validate_spectrum(u,v,m,p,q)
        if m<1100:
            row["lift"]=validate_lift(u,v,m)
        print(json.dumps(row),flush=True)
