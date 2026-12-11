"""Histogram cosets without allocating a field-size log table."""
import csv
import sys
from collections import Counter
from math import ceil, gcd, isqrt, lcm, log
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "w3_noncurve_weak"))
from search_rows import Field, encode, np, prime_factors


def profile(p,q,k):
    f = Field.__new__(Field)
    f.p = p
    f.a,f.b = next((a,b) for a in range(p) for b in range(1,p)
                   if all((t**3+a*t+b)%p for t in range(p)))
    n = p**3-1
    one = (1,0,0)
    factors=prime_factors(n)
    g = next((a,b,0) for b in range(1,p) for a in range(p)
             if all(f.power((a,b,0),n//r)!=one for r in factors))
    gen = f.power(g,n//q)
    h = [one]
    for _ in range(1,q):
        h.append(f.mul(h[-1],gen))
    assert f.mul(h[-1],gen)==one and len(set(h))==q
    reps = [f.power(g,i) for i in range(k)]
    a = np.concatenate([np.array(f.mul(v,np.array(h).T)).T for v in reps])
    def keys(x):
        return encode(np.column_stack(f.power(tuple((x%p).T),q)),p)
    pair,triple = Counter(),Counter()
    for r in reps:
        pair.update(map(int,keys(a+r)))
        for i in range(0,len(a),max(1,32000//len(a))):
            block=a[i:i+max(1,32000//len(a))]
            vals,counts=np.unique(keys((block[:,None,:]+a+r).reshape(-1,3)),return_counts=True)
            triple.update(dict(zip(map(int,vals),map(int,counts))))
    pair[0]*=q
    triple[0]*=q
    def mass(tab):
        return q*(sum(tab.values())-tab[0])+tab[0]
    def holes(tab):
        return n//q-sum(bool(v) and bool(c) for v,c in tab.items())
    assert mass(pair)==len(a)**2 and mass(triple)==len(a)**3
    repaired=triple.copy()
    repaired.update({v:3*c for v,c in pair.items()})
    repaired.update({int(v):3 for v in keys(np.array(reps))})
    repaired[0]+=1
    assert mass(repaired)==(len(a)+1)**3
    pair_plus=pair.copy()
    pair_plus.update({int(v):2 for v in keys(np.array(reps))})
    pair_plus[0]+=1
    assert mass(pair_plus)==(len(a)+1)**2
    norm_image=q//gcd(q,p*p+p+1)
    scalar=gcd(q,p-1)
    tr0=sum((3*x-2*f.a*z)%p==0 for x,_,z in h)
    hs=set(h)
    normalized=sum(tuple((-i-j)%p for i,j in zip(one,x)) in hs for x in h)
    if k==1:
        assert triple[0]==q*normalized
        if scalar==1 and norm_image==1:
            assert normalized==2*tr0
    normal=one
    plane0=plane=0
    for _ in range(n//lcm(q,p-1)):
        x,_,z=f.mul(normal,a.T)
        freq=np.bincount((3*x-2*f.a*z)%p,minlength=p)
        plane=max(plane,int(freq.max()))
        plane0=max(plane0,int(freq[0]))
        normal=f.mul(normal,g)
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)])
    line=1
    for r in reps:
        diff=(a-r)%p
        diff=diff[np.any(diff!=0,axis=1)]
        pivot=diff[np.arange(len(diff)),(diff!=0).argmax(axis=1)]
        line=max(line,1+int(np.unique(encode(diff*inv[pivot,None],p),return_counts=True)[1].max()))
    first_nonzero=a[np.arange(len(a)),(a!=0).argmax(axis=1)]
    radial_keys=encode(a*inv[first_nonzero,None],p)
    radial_max=int(np.unique(radial_keys,return_counts=True)[1].max())
    return dict(p=p,q=q,k=k,scalar=scalar,norm_image=norm_image,trace0=tr0,
                normalized_H=normalized,R3zero=triple[0],missing_cosets=holes(triple),
                cosets=n//q,R3nz=max(c for v,c in triple.items() if v),R2=max(pair.values()),
                plane0=plane0,plane=plane,line=line,plus0_holes=q*holes(repaired),
                plus0_R3=max(repaired.values()),plus0_R2=max(pair_plus.values()),
                plus0_plane=max(plane,plane0+1),
                plus0_line=max(line,1+radial_max))


if __name__=='__main__':
    inputs=[(13,61,1),(83,367,1),(109,571,1),(251,1471,1),(257,1087,1),
            (397,1699,1),(449,2083,1),(191,403,1),(263,763,1),(337,883,1),
            (347,1327,1),(379,787,1)]
    for p in [107,163,191]:
        divisors=[q for q in range(p//2,2*p+1) if (p*p+p+1)%q==0 and gcd(q,p-1)==1]
        if divisors:
            q=min(divisors,key=lambda q:abs(q-p))
            inputs.extend((p,q,k) for k in [1,2,3])
    if sys.argv[1:]==['--windows']:
        inputs=[]
        for p in range(251,401):
            if any(p%r==0 for r in range(2,isqrt(p)+1)):
                continue
            slow=p*log(p)**(1/3)
            for q in range(ceil(slow),6*p+1):
                if (q<=2*slow or 4*p<=q) and (p*p+p+1)%q==0 and gcd(q,p-1)==1:
                    inputs.append((p,q,1))
    for i,args in enumerate(inputs):
        row=profile(*args)
        if i==0:
            writer=csv.DictWriter(sys.stdout,row,lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()
