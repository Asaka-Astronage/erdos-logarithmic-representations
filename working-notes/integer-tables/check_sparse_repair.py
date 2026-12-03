"""Finite residue and sparse-recurrence tests for a single displaced sum."""
from collections import Counter
from math import gcd, lcm
from cyclotomic_repair import divisors, phi
from run_cyclotomic_census import surviving_addresses


def surface(m, delta, h, degree, period=0):
    """Whether the prefix, isolated block or sparse first difference suffices."""
    n=m*m
    g=gcd(n,delta)
    c=max(h,n-1-delta-h)
    # A clean prefix of length c gives a full factor if degree(P)<ceil(c/2).
    if (c+1)//2 > g-1+degree:
        return 'prefix'
    low=max(m-1,(c+1)//2)
    if period and (g-min(g,c)+2*period <= low):
        return 'isolated'
    if period and delta//g < n//g-1 and (low>=2*period or g>=4*period):
        return 'interior block'
    gap=max(delta, h, n-delta-h)
    if gap-(g-1-low+degree)-2 >= (2*m+1)*degree:
        return 'sparse difference'
    return ''


def search_tail(s,c):
    cap=4*s**4*c**4+81
    boundary=c+3+(3*cap+s-1)//s
    small=[]
    for L in range(max(3,c+1),boundary):
        m=s*L
        if m%2 or gcd(c,L)!=1:
            continue
        n=m*m
        g=s*m
        q=0
        for u in (abs(L-2*c),3*L-2*c):
            if u:
                u//=u&-u
                q=max(q,gcd(u,(n//2-1)*(n//2+1)))
        assert q<=cap
        # Only conditions uniform for all h, hence using smallest possible clean arm.
        d=n-c*g
        clean=c*g//2
        low=max(m-1,(clean+1)//2)
        if c>=2 and (g>=4*q or low>=2*q):
            continue
        if (clean+1)//2>g-1+q:
            continue
        if d-(g-1-low+q)-2 >= (2*m+1)*q:
            continue
        small.append((s,L,c))
    return boundary,small


def check_small_cases(cases):
    accepted=Counter()
    open_by_m=Counter()
    open_cases=[]
    for s,L,c in cases:
        m=s*L;n=m*m;g=s*m;d=n-c*g
        for h, orders in surviving_addresses(n,d,m).items():
            if not orders:
                continue
            r=sum(phi(v) for v in orders)
            q=lcm(*(v//2 for v in orders))
            reason=surface(m,d,h,r,q)
            if reason:
                accepted[reason]+=1
            else:
                open_by_m[m]+=1
                open_cases.append((m,d,h,tuple(orders)))
    return dict(accepted),dict(open_by_m),open_cases


def audit_pulses():
    # Generic signed quotients with gaps and prescribed root factors.
    from itertools import combinations
    tests=splits=0
    for width in range(1,7):
        for mid in combinations(range(1,width),min(2,width-1)):
            poly=[1]+[int(j in mid) for j in range(1,width)]+[1]
            for sites in combinations(range(11),3):
                for g in (1,2,4,6):
                    w=[int(i in sites)-int(i-g in sites) for i in range(11+g)]
                    product=[sum(poly[j]*w[k-j] for j in range(width+1) if 0<=k-j<len(w))
                             for k in range(len(w)+width)]
                    tests+=1
                    for l in range(len(product)-width):
                        if any(w[l:l+width]) or l+width>len(w):
                            continue
                        a=[sum(poly[j]*w[k-j] for j in range(width+1) if 0<=k-j<l)
                           for k in range(len(product))]
                        assert a[:l+width]==product[:l+width] and not any(a[l+width:])
                        splits+=1
    return tests,splits


if __name__=='__main__':
    import os
    import time
    while os.getloadavg()[0]>18:
        time.sleep(3)
    scans=0;cases=[]
    for s,c in [(s,1) for s in range(2,20)]+[(2,c) for c in range(2,8)]:
        bound,tail=search_tail(s,c)
        scans+=bound-max(3,c+1);cases+=tail
    print('Coarse bounded (s,c,L) positions:',scans,'unclassified triples:',cases,flush=True)
    a,b,rem=check_small_cases(cases)
    print('Rechecked actual addresses:',a,'small residual:',b,flush=True)
    from integer_census import candidates
    from cyclotomic_repair import bad_candidates
    for m,d,h,orders in rem:
        assert m<1000,(m,d,h,orders)
        tests,actual,failures=bad_candidates(m,m,h,h+d,orders)
        assert not failures,(m,d,h)
    print('Final integer masks verified at',len(rem),'addresses',flush=True)
    print('Signed-difference convolution tests and exact splits:',audit_pulses(),flush=True)
