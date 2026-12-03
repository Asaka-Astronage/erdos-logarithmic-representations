"""Independent checks of the large-divisor argument for half displacements."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json

from cyclotomic_repair import divisors, moebius, primes
from half_euler_search import admissible_values
from run_cyclotomic_census import surviving_addresses


def audit_high():
    total=Counter()
    for m in range(6,1202,2):
        g=m*m//2
        h0=(g+3)//4
        high={}
        for sign in (-1,1):
            for v in divisors(g+sign):
                if v==g+sign or v<=1:
                    continue
                if v>=h0:high[v]=sign
                total['allowed proper odd divisors']+=1
        assert all(s==1 and 3*v==g+1 for v,s in high.items())
        ds=[k for k in (1,2,3,4) if g%k==0 and g//k>=h0]
        for bits in product((0,1),repeat=len(ds)):
            chosen=dict(zip(ds,bits))
            co={k:sum(chosen[j]*moebius(k//j) for j in ds if k%j==0) for k in ds}
            assert all(abs(co.get(k,0))<=1 for k in (2,3,4))
            exponent2=-(co.get(2,0)+2*co.get(4,0))
            exponent3=-co.get(3,0)
            assert abs(exponent2)<=3 and abs(exponent3)<=1
            total['high ordinary divisor masks']+=1
        if high and m>=10:
            u=next(iter(high))
            h=u-1
            assert h%2==0 and 2*u-1==max(h,g-1-h)
            assert (m//2<=4) or (2*(u-1))%(m//2)
            total['possible high exceptional widths']+=1
    return total


def audit_external():
    cnt=Counter()
    for m in range(4,91,2):
        g=m*m//2
        for hs,orders in surviving_addresses(2*g,g,m).items():
            if hs%2:
                assert not orders
                continue
            space=[o//2 for o in orders]
            for take in range(1,min(5,len(space))+1):
                for sub in combinations(space,take):
                    co=Counter()
                    for u in sub:
                        for d in divisors(u):co[d]+=moebius(u//d)
                    assert sum(co.values())==0
                    low=[d for d,k in co.items() if d>1 and k and d<(g+3)//4]
                    high=[d for d,k in co.items() if d>1 and k and d>=(g+3)//4]
                    low_chain=sorted([(k,v) for d in low for k,v in ((d,-co[d]),(2*d,co[d]))
                                      if k<(g+3)//4])
                    if all(abs(v)==1 for k,v in low_chain) and all(k1%k0==0 and v1==-v0 for (k0,v0),(k1,v1) in zip(low_chain,low_chain[1:])):
                        assert len(low)<=1
                        if not low:
                            assert len(high)==1 and 3*high[0]==g+1 and hs==high[0]-1
                        if low and g%3==0:
                            assert not high and co[low[0]]==1 and co[1]==-1
                    cnt['external subsets and addresses']+=1
    return cnt


def audit_edges():
    checks=0
    for u in range(3,91,2):
        g=3*u-1; h=u-1; n=2*g
        quot=[]
        for i in range(n):
            f=1+(i==h+g)-(i==h)
            quot.append(f-(quot[i-u] if i>=u else 0))
        assert quot[:u-1]==[1]*(u-1) and quot[u-1:2*u-1]==[0]*u
        assert set(quot)=={0,1}
        for degree in range(min(2*u,12)):
            for mask in range(1<<degree):
                a={0,degree}|{j for j in range(degree) if mask>>j&1}
                a|={degree-j for j in a}
                points=sorted(a)
                gaps=[j for j in range(1,len(points)) if points[j]-points[j-1]>u]
                assert len(gaps)<=1 and (not gaps or gaps[0]*2==len(a))
                checks+=1
    return checks


def finite():
    small={m:m*m//2 for m in range(4,50,2)}
    rows={}
    for l in Path('integer_shards.jsonl').read_text().splitlines():
        r=json.loads(l)
        m,d=r['case']
        if m in small and d==small[m]:rows[m]=r
    assert rows.keys()==small.keys()
    assert all(not row['unknown'] and not row['failures'] for row in rows.values())
    pos=0
    for a,b,h,d,p in ((4,5,4,14,[0,1,5,6]),(4,7,6,20,[0,1,7,8])):
        n=a*b;g=n//2
        o=surviving_addresses(n,g,b)[h]
        support=sum(1<<k for k in p)
        masks,_=admissible_values(a,g,tuple(o),True,(max(h,n-1-d)+1)//2,partner_size=b)
        assert support in masks
        pos+=1
    return len(rows),sum(r['all_addresses'] for r in rows.values()),sum(r['tested_addresses'] for r in rows.values()),pos

if __name__=='__main__':
    import os,time
    while os.getloadavg()[0]>18:time.sleep(3)
    print('High roots and multiplicities:',dict(audit_high()),flush=True)
    print('External signed exponents:',dict(audit_external()),flush=True)
    print('Symmetric pieces and separated interval lengths:',audit_edges(),flush=True)
    print('Small square sizes, all half addresses, surviving addresses, rectangular positive controls:',finite(),flush=True)
