"""One-scar half displacements, pruning cyclotomic products by their exact prefix digits."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
from pathlib import Path
import json
import os
import time

from check_isolated_polynomials import repeated_two_possible
from check_sparse_repair import surface
from cyclotomic_repair import divisors, moebius, phi, primes, value_one
from integer_census import at_two, direct_repair, exact_mask_product
from run_cyclotomic_census import surviving_addresses


def admissible_values(m, g, outer, twice, prefix, partner_size=None):
    orders={d for d in divisors(g) if d>1} | set(outer)
    indices=sorted(set(k for d in orders for k in divisors(d)),reverse=True)
    multiplicity=[(2 if d==2 and twice else 1) if d in orders else 0 for d in indices]
    partner_size = m if partner_size is None else partner_size
    n=m*partner_size
    vals=[at_two(d) if e else 1 for d,e in zip(indices,multiplicity)]
    weights=[value_one(d) if e else 1 for d,e in zip(indices,multiplicity)]
    degrees=[phi(d) if e else 0 for d,e in zip(indices,multiplicity)]
    lower=[[(j,moebius(d//k)) for j,k in enumerate(indices) if k<d and d%k==0 and moebius(d//k)]
           for d in indices]
    tailweight=[1]*(len(indices)+1)
    for i in reversed(range(len(indices))):
        tailweight[i]=tailweight[i+1]*weights[i]**multiplicity[i]

    euler=[0]*len(indices)
    stats=Counter()
    accepted=set()

    def walk(i,num,w,degree,bad,prev,sign):
        if i==len(indices):
            if w!=m or not bad or sign>0:
                return
            stats['chain products']+=1
            if num.bit_length()==degree+1 and num.bit_count()==m and not direct_repair(num,m,g):
                accepted.add(num)
            return
        if tailweight[i]%(m//w):
            return
        d=indices[i]
        for e in range(multiplicity[i]+1):
            w1=w*weights[i]**e
            deg1=degree+degrees[i]*e
            if m%w1 or deg1>n-partner_size:
                continue
            coef=euler[i]+e
            pnext,snext=prev,sign
            if d<prefix and coef:
                if abs(coef)!=1 or (prev and (prev%d or sign==coef)):
                    continue
                pnext,snext=d,coef
            if e:
                for j,delta in lower[i]:euler[j]+=e*delta
            walk(i+1,num*vals[i]**e,w1,deg1,bad or (e and (d in outer or e==2)),pnext,snext)
            if e:
                for j,delta in lower[i]:euler[j]-=e*delta

    walk(0,1,1,0,False,0,0)
    return accepted,stats


def audit_small():
    from check_digital_cutoffs import tables
    from itertools import product
    checked=0
    for length in (2,3,4):
        for bases in product((2,3,4),repeat=length):
            for owners in product((0,1),repeat=length):
                a,b=tables(bases,owners)
                n=len(a)*len(b)
                mask=sum(1<<j for j in a)
                exps=Counter()
                u=1
                for base,owner in zip(bases,owners):
                    if owner==0:
                        exps[u]-=1
                        exps[u*base]+=1
                    u*=base
                factors=1
                for d in divisors(n):
                    if d>1 and sum(v for k,v in exps.items() if k%d==0)==1:
                        factors*=at_two(d)
                assert factors==mask
                nz=[(d,e) for d,e in sorted(exps.items()) if e]
                assert all(abs(e)==1 for d,e in nz)
                assert (not nz or nz[0][1]==-1) and all(t%d==0 and f==-e for (d,e),(t,f) in zip(nz,nz[1:]))
                checked+=1
    return checked


def certify(m):
    n=m*m;g=n//2
    counts=Counter()
    if m%2 or len(primes(m))==1:
        return counts
    groups=defaultdict(list)
    for h,outer in surviving_addresses(n,g,m).items():
        has2=(h%2==0 and repeated_two_possible(m,h,outer))
        all_orders=list(outer)+([2] if has2 else [])
        if not all_orders:
            continue
        from math import lcm
        q=lcm(*(v//2 for v in all_orders))
        r=sum(phi(v) for v in all_orders)
        if surface(m,g,h,r,q):
            continue
        groups[tuple(outer),has2].append(h)
    for (o,twice),hs in groups.items():
        while os.getloadavg()[0]>18:time.sleep(3)
        prefix=(min(max(h,g-1-h) for h in hs)+1)//2
        candidates,stats=admissible_values(m,g,o,twice,prefix)
        counts.update(stats)
        counts['groups']+=1
        counts['addresses']+=len(hs)
        counts['candidate masks']+=len(candidates)
        target=(1<<n)-1
        step=(1<<g)-1
        for h in hs:
            f=target+(step<<h)
            for p in candidates:
                k,rem=divmod(f,p)
                if not rem and k.bit_count()==m and exact_mask_product(p,k,n,h,h+g):
                    raise AssertionError(('nonrepairable pair',m,h,p,k))
    return counts


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('max_m',type=int)
    parser.add_argument('--seconds',type=int,default=3120)
    args=parser.parse_args()
    path=Path('half_euler_checks.jsonl')
    prior={json.loads(l)['m'] for l in path.read_text().splitlines()} if path.exists() else set()
    print('Exact digit masks audited:',audit_small(),flush=True)
    until=time.monotonic()+args.seconds
    for m in range(4,args.max_m+1,2):
        if m in prior or len(primes(m))==1:
            continue
        if time.monotonic()>=until:
            break
        rec={'m':m,'checks':dict(certify(m))}
        with path.open('a') as f:f.write(json.dumps(rec,separators=(',',':'))+'\n')
        if m%50==0:print(rec,flush=True)
