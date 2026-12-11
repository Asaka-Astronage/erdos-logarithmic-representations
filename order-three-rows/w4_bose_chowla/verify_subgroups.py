"""Check every nonzero target orbit via direct additive pair lookup."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "w3_noncurve_weak"))
from search_rows import Field, np, prime_factors


def verify(p,q):
    n=p**3-1
    one=(1,0,0)
    f=Field.__new__(Field)
    f.p=p
    f.a,f.b=next((a,b) for a in range(p) for b in range(1,p)
                 if all((i**3+a*i+b)%p for i in range(p)))
    factors=prime_factors(n)
    g=next((a,b,0) for b in range(1,p) for a in range(p)
           if all(f.power((a,b,0),n//r)!=one for r in factors))
    generator=f.power(g,n//q)
    h=[one]
    while len(h)<q:
        h.append(f.mul(h[-1],generator))
    assert len(set(h))==q and f.mul(h[-1],generator)==one
    h=np.array(h)
    # Each fixed first coordinate gives distinct pair targets.
    pair=np.zeros((p,p,p),dtype=np.uint16)
    for x in h:
        pair[tuple(((x+h)%p).T)]+=1
    assert int(pair.sum())==q*q
    def triples(target):
        return int(pair[tuple(((target-h)%p).T)].sum())
    zero=triples(np.zeros(3,dtype=int))
    reps=[one]
    while len(reps)<n//q:
        reps.append(f.mul(reps[-1],g))
    counts=np.array([triples(v) for v in reps])
    assert q*int(counts.sum())+zero==q**3
    pairs=pair[tuple(np.array(reps).T)]
    repaired=counts+3*pairs
    repaired[0]+=3
    assert q*int(repaired.sum())+zero+3*int(pair[0,0,0])+1==(q+1)**3
    assert not np.any(repaired==0)
    return zero,int((counts==0).sum()),int(pair.max()),int(counts.max()),int(repaired.max())


def trace_gcd(p,q):
    """Monic gcd, constant coefficient first, over the prime field."""
    a=[p-1]+[0]*(q-1)+[1]
    b=[1,1]+[0]*(p-1)+[1]
    while b:
        inverse=pow(b[-1],-1,p)
        while len(a)>=len(b):
            offset=len(a)-len(b)
            scale=a[-1]*inverse%p
            for i,c in enumerate(b):
                a[offset+i]=(a[offset+i]-scale*c)%p
            while a and a[-1]==0:
                a.pop()
        a,b=b,a
    inverse=pow(a[-1],-1,p)
    return [c*inverse%p for c in a]


if __name__=='__main__':
    for p,q,expected in [(109,571,(0,0,6,267,267)),(263,1417,(0,0,6,330,330))]:
        result=verify(p,q)
        assert result==expected
        print(p,q,*result)
    for p,q,degree in [(109,571,0),(251,1471,12),(263,1417,0)]:
        coeff=trace_gcd(p,q)
        assert len(coeff)-1==degree
        print("trace-gcd",p,q,coeff)
