"""Exact finite test of signed transfers. Direct pair totals check the convolution formula."""
from collections import Counter
from fractions import Fraction
from math import comb


def check_transfers():
    ell = 8
    holes = {257, 259, 2048}
    moves = {257:261, 259:261, 2048:2050}
    sums = [257, 514, 538, 901, 2048, 2068, 2070, 2079, 2111, 2182, 2305, 2693]
    top = max(sums)
    kmax = top//2
    # One common denominator for both numerator polynomials and the central binomials.
    denominator = ell * 4**(ell+kmax)
    central = [comb(2*k,k)*4**(kmax-k) for k in range(kmax+1)]
    dl = [4**ell]+[-comb(2*i,i)*4**(ell-i)//(2*i-1) for i in range(1,ell+1)]
    p = []
    for index in range(top+1):
        k = index//2
        avg = sum(central[k-j] for j in range(3*ell,min(4*ell,k+1)))
        even = ell*sum(v*central[k-j] for j,v in enumerate(dl[:k+1]))
        numerator = avg*4**ell if index%2 else even + avg*(4**ell-comb(2*ell,ell))
        p.append(numerator)
    assert p[0]==denominator and not any(p[1:2*ell+2])
    checked=0
    for v in (1,2,5,11,21,40):
        for i in range(1,min(300,len(p)-2*v)):
            assert 4**v*p[i+2*v]>=comb(2*v,v)*p[i]
            checked+=1
    print('same-parity shifts: central-binomial lower bound checked',checked,'times')
    new = p.copy()
    for src,dst in moves.items():
        new[src] -= p[src]
        new[dst] += p[src]
    assert sum(p)==sum(new) and not any(new[i] for i in holes)
    delta = set(moves)|set(moves.values())
    exceptional = delta | {i+j for i in delta for j in delta}
    types = Counter()
    signed = Counter()
    for s in sums:
        def getter(i):
            return p[i] if i>=0 else 0

        edges = [(i,s-i) for i in range(1,(s+1)//2)]
        mass = {(i,j):new[i]*new[j] for i,j in edges if i not in holes and j not in holes and j!=2*i}
        assert sum(p[i]*p[s-i] for i in range(s+1))==2*denominator**2
        target = Fraction(denominator**2-denominator*new[s])
        if s%2==0:
            target -= Fraction(new[s//2]**2,2)
        if s in exceptional:
            ratio = target/sum(mass.values())
            assert ratio>0 and sum(v*ratio for v in mass.values())==target
            types['exceptional']+=1
            continue
        used=set()
        for i,j in edges:
            if (i,j) in mass or not new[i]*new[j]:
                continue
            edge=next(e for v in range(1,40) if (e:=tuple(sorted((i+2*v,j-2*v)))) in mass and mass[e]>0)
            mass[edge]+=new[i]*new[j]
            used.add(edge)
        before = sum(mass.values())
        charges = []
        for u,dest in moves.items():
            t = s-u
            if 32*t>=s:
                charges.append(('middle',t,p[u]*(getter(t)-getter(s-dest))))
            else:
                charges.extend([('near',t,p[u]*getter(t)),('near',s-dest,-p[u]*getter(s-dest))])
        assert before+sum(amount for _,_,amount in charges)==target
        for region,w,amount in charges:
            if not amount:
                continue
            # Allocate at most one base edge mass to each altered coordinate, of either sign.
            types[region]+=1
            signed[region,1 if amount>0 else -1]+=1
            remaining=abs(amount)
            for v in range(1,s//4):
                first=s//2-v if region=='middle' else 8*w+v
                if not 0<first<s-first:
                    continue
                edge=first,s-first
                if edge in used or not mass.get(edge):continue
                used.add(edge)
                step=min(remaining,new[first]*new[s-first])
                mass[edge]+=step if amount>0 else -step
                remaining-=step
                if not remaining:break
            assert remaining==0
        assert all(v>=0 for v in mass.values()) and sum(mass.values())==target
        # Independent direct reconstruction includes the root edge and squared diagonal probability.
        actual = 2*sum(mass.values())+2*denominator*new[s]+(new[s//2]**2 if s%2==0 else 0)
        assert actual==2*denominator**2
    assert signed['near',1] and signed['near',-1] and signed['middle',-1]
    print('signed transfers: holes', sorted(holes), 'sums',len(sums), 'cases',dict(types),
          'signed nonzero charges',dict(signed))
