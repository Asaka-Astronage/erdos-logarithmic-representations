"""Search one-scar reciprocal factors by exact integer evaluation, cached by possible orders."""
import json
import os
import signal
import time
from collections import defaultdict
from datetime import datetime
from functools import lru_cache
from math import gcd
from pathlib import Path

from cyclotomic_repair import divisors,phi,value_one,primes
from run_cyclotomic_census import surviving_addresses

@lru_cache(None)
def at_two(t):
    value=(1<<t)-1
    for d in divisors(t):
        if d!=t:value//=at_two(d)
    return value

def direct_repair(p,a,g):
    j=(1<<g)-1
    q,r=divmod(j,p)
    return r==0 and a*q.bit_count()==g

def points(p):
    r=[]
    while p:
        b=p&-p;r.append(b.bit_length()-1);p-=b
    return r

class End(Exception):pass
def checkload(end):
    while os.getloadavg()[0]>18:
        if time.time()>=end:raise End
        time.sleep(4)
    if time.time()>=end:raise End

def exact_mask_product(p,q,n,h,d):
    if p.bit_length()+q.bit_length()!=n+1:return False
    x,y=points(p),points(q)
    counts=bytearray(n) if min(len(x),len(y))<=254 else [0]*n
    for i in x:
        for j in y:counts[i+j]+=1
    return all(v==1+(l==d)-(l==h) for l,v in enumerate(counts))

# Candidates depend on the orders, independently of the particular defect address.
# The end time does not change during a run and the cache only holds completed calls.
@lru_cache(maxsize=128)
def candidates(a,b,g,extra,twice,end):
    n=a*b
    orders=[(t,False) for t in divisors(g) if t>1]
    orders.extend((t,True) for t in extra)
    if twice:orders.append((2,True))
    orders.sort(key=lambda v:(value_one(v[0])==1,-phi(v[0])))
    specs=[(value_one(t),phi(t),at_two(t),bad) for t,bad in orders]
    tested=0;nodes=0
    out=set()
    def walk(i,num,w,degree,bad):
        nonlocal tested,nodes
        nodes+=1
        if nodes%32768==0:checkload(end)
        if i==len(specs):
            if w!=a or not bad:return
            tested+=1
            if num.bit_length()==degree+1 and num.bit_count()==a and not direct_repair(num,a,g):
                out.add(num)
            return
        val,ph,c,takebad=specs[i]
        walk(i+1,num,w,degree,bad)
        if a%(w*val)==0 and degree+ph<=n-b:
            walk(i+1,num*c,w*val,degree+ph,bad or takebad)
    walk(0,1,1,0,False)
    return tested,tuple(out)

def test_group(a,b,hlist,delta,cands,end):
    n=a*b;j=(1<<n)-1;step=(1<<delta)-1
    ww=[];tests=0
    for i,h in enumerate(hlist):
        if i%64==0:checkload(end)
        f=j+(step<<h)
        for p in cands:
            tests+=1
            q,r=divmod(f,p)
            if r==0 and q.bit_count()==b and exact_mask_product(p,q,n,h,h+delta):
                ww.append((points(p),points(q),h,h+delta))
    return tests,ww

def search(end,max_m,outfile,include_prime=False):
    def timeout(_s,_f):raise TimeoutError
    signal.signal(signal.SIGPROF,timeout)
    path=Path(outfile)
    past={}
    if path.exists():
        for l in path.read_text().splitlines():
            v=json.loads(l);past[tuple(v['case'])]=v
    sizes=[m for m in range(4,max_m+1) if include_prime or m not in primes(m)]
    for limit in (1,5,20,90,300):
        for m in sizes:
            n=m*m
            for delta in range(m,n-2,m):
                prev=past.get((m,delta))
                if prev and (not prev['unknown'] or prev['limit']>=limit):continue
                checkload(end)
                need=surviving_addresses(n,delta,m)
                groups=defaultdict(list);g=gcd(delta,n)
                for h,ext in need.items():
                    groups[tuple(ext),2*delta==n and g%2==0 and h%2==0].append(h)
                count=tests=0;unknown=[];fail=[]
                for (ext,twice),hs in groups.items():
                    signal.setitimer(signal.ITIMER_PROF,limit)
                    try:
                        ct,sp=candidates(m,m,g,ext,twice,end)
                        count+=ct
                        q,ex=test_group(m,m,hs,delta,sp,end)
                        tests+=q;fail.extend(ex)
                    except TimeoutError:
                        unknown.extend(hs)
                    finally:signal.setitimer(signal.ITIMER_PROF,0)
                rec={'case':[m,delta],'limit':limit,'all_addresses':n-2-delta,'group_count':len(groups),
                     'tested_addresses':len(need),'candidate_leaves_by_group':count,'integer_divisions':tests,
                     'unknown':sorted(unknown),'failures':fail}
                with path.open('a') as f:f.write(json.dumps(rec,separators=(',',':'))+'\n')
                past[m,delta]=rec
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('stop')
    ap.add_argument('--max-m',type=int,default=160)
    ap.add_argument('--output',default='integer_shards.jsonl')
    args=ap.parse_args()
    try:search(datetime.fromisoformat(args.stop).timestamp(),args.max_m,args.output)
    except End:pass
