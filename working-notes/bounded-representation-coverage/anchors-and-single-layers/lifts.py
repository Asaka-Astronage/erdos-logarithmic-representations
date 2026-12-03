"""Anchored triples in Ruzsa CRT tables, with ordinary integer lift heights."""
from collections import Counter
from profiles import ruzsa


def triples(p, table, f, unit=1, shift=0):
    m = p*(p-1)
    original = ruzsa(p)
    g = next(x % p for x in original if x % (p-1) == 1)
    by_parameter = {d % p: table[d] for d in original}
    anchor = (f-shift)*pow(unit, -1, m) % m
    b, c = anchor % p, pow(g, anchor, p)
    assert b != c
    edges = []
    for x in range(1,p):
        if x == c:
            continue
        y = c*(x-b)*pow(x-c,-1,p) % p
        z = (x+y-b) % p
        if y and z:
            a1, a2, a3 = (by_parameter[i] for i in (x,y,z))
            assert (a1+a2-a3-f) % m == 0
            edges.append((a1,a2,a3))
    return edges


def exhaustive():
    cases = 0
    for p in (3,5,7,11):
        m = p*(p-1)
        d = ruzsa(p)
        for u in (1,m-1):
            for w in (0,2):
                lifted = {x:(u*x+w)%m + (m if x%3==1 else 0) for x in d}
                pts = list(lifted.values())
                brute = Counter(a+b-c for a in pts for b in pts for c in pts)
                for f in range(m):
                    if f in {a%m for a in pts}:
                        continue
                    edges = triples(p,lifted,f,u,w)
                    assert len(edges) == sum(n for k,n in brute.items() if (k-f)%m == 0)
                    assert sum(a+b-c==f for a,b,c in edges) == brute[f]
                    cases += 1
    print('affine modular and ordinary triple cross-checks', cases)


if __name__ == '__main__':
    exhaustive()
    for p in (11,29,67,251,1009):
        m = p*(p-1)
        d = ruzsa(p)
        for name, heights in [('upper',[1]*len(d)),('split',[int(2*x>=m) for x in d])]:
            lifted = {x:x+m*h for x,h in zip(d,heights)}
            edges = triples(p,lifted,0)
            exact = sum(a+b==c for a,b,c in edges)
            print(p,name,'modular',len(edges),'integer',exact,'integer/p',round(exact/p,6))
    # An affine exponential-linear membership test for {1,3,4,8}.
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        roots = [z for z in range(1,p) if (2*(z**3-1)-3*(z**2-1))%p==0
                 and (2*(z**7-1)-7*(z**2-1))%p==0]
        assert roots == ([1,11] if p==23 else [1])
    print('prefix polynomial identities checked for primes 5 through 97')
