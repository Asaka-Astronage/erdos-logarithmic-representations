"""Finite exact test of redistributing a deleted vertex, a forbidden edge, and an exceptional sum."""
from collections import Counter
from fractions import Fraction as F

def check_transfer():
    n, ell = 6006, 8
    holes = {n//3, 2*n//3, n//2}
    test_sums = [n//3+22,n//3+60,n//3+200,n//2,2*n//3,2*n//3+22,2*n//3+401]
    # Integer coefficient of z^i in the Round 5 profile, with a common
    # denominator across all i. The convolution is then integer arithmetic.
    top = max(test_sums)//2
    central = [1]
    for k in range(1,top+1):
        central.append(central[-1]*(4*k-2)//k)
    base = 4**(top+ell)
    den = base*ell
    p = []
    def c(k):
        return central[k]*(base//4**k) if k>=0 else 0
    for i in range(max(test_sums)+1):
        k=i//2
        shift=sum(c(k-v) for v in range(3*ell,4*ell))
        if i%2:
            p.append(shift)
        else:
            dt=ell*c(k)
            for j in range(1,min(k,ell)+1):
                dt-=ell*central[j]*(c(k-j)//4**j)//(2*j-1)
            p.append(dt+shift-central[ell]*(shift//4**ell))
    assert p[0]==den and not any(p[1:2*ell+2])
    types=Counter()
    def forbidden(i,j):
        return max(i,j)==2*min(i,j)
    for s in test_sums:
        edges=[(i,s-i) for i in range(1,(s+1)//2)]
        valid={e for e in edges if not holes.intersection(e) and not forbidden(*e)}
        mass={e:p[e[0]]*p[e[1]] for e in valid}
        half = p[s//2] if s%2==0 else 0
        raw=sum(p[i]*p[j] for i,j in edges)
        assert 2*raw+half**2+2*den*p[s]==2*den**2
        target=den**2-(0 if s in holes else den*p[s])-F(0 if s%2 or s//2 in holes else half**2,2)
        before=sum(mass.values())
        assert before<=target
        if s in holes or (s%2==0 and s//2 in holes):
            factor=F(target,before)
            assert sum(v*factor for v in mass.values())==target
            types['exceptional whole sum']+=1
            continue
        for i,j in edges:
            if (i,j) in valid or not p[i]*p[j]:continue
            if holes.intersection((i,j)):
                t=j if i in holes else i
                if 32*t<s:
                    candidates=[(8*t+v,s-8*t-v) for v in range(1,11)]
                    name='star near small partner'
                else:
                    candidates=[(s//2-v,s-s//2+v) for v in range(1,11)]
                    name='star near midpoint'
            else:
                candidates=[(i+2*v,j-2*v) for v in range(1,11)]
                name='bounded-degree forbidden'
            e=next(e for a,b in candidates if (e:=tuple(sorted((a,b)))) in valid and p[a]*p[b]>0)
            mass[e]+=p[i]*p[j]
            types[name]+=1
        assert sum(mass.values())==target
    assert len(types)==4
    print('thin profile, N=6006, seven sums; exact repaired totals;',dict(sorted(types.items())))
