"""Certify all small even squares from F-F* with no previous search or order catalogue."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
import os
import time

from cyclotomic_repair import divisors, phi, value_one
from integer_census import at_two, direct_repair, exact_mask_product, points


@lru_cache(None)
def minus_one_orders(length):
    if length == 0:
        return ()
    return tuple(t for t in divisors(2*length) if length % t)


@lru_cache(maxsize=20000)
def test_masks(a,b,g,extra):
    n=a*b
    candidates=set()
    usual=[t for t in divisors(g) if t>1]
    orders=sorted([(t,False) for t in usual]+[(t,True) for t in extra],
                  key=lambda kv:(value_one(kv[0])==1,-phi(kv[0])))
    specs=[(value_one(t),phi(t),at_two(t),e) for t,e in orders]
    def collect(i,w,degree,num,external):
        if i==len(specs):
            if external and w==a and num.bit_length()==degree+1 and num.bit_count()==a:
                if not direct_repair(num,a,g):
                    candidates.add(num)
            return
        size,deg,v,outside=specs[i]
        collect(i+1,w,degree,num,external)
        if a%(w*size)==0 and degree+deg<=n-b:
            collect(i+1,w*size,degree+deg,num*v,external or outside)
    collect(0,1,0,1,False)
    return candidates


def inspect(a,b,delta,cache,stats,failures):
    n=a*b
    g=gcd(n,delta)
    step=(1<<delta)-1
    full=(1<<n)-1
    for h in range(1,n-1-delta):
        d=h+delta
        F=full+(step<<h)
        length=abs(n-1-d-h)
        extra=[]
        for t in minus_one_orders(length):
            if phi(t)>n-b:
                continue
            e=at_two(t)
            if g%t==0:
                e=e*e
            if not F%e:
                extra.append(t)
        stats['addresses']+=1
        if not extra:
            continue
        key=(a,b,g,tuple(extra))
        if key not in cache:
            cache[key]=test_masks(*key)
        for p in cache[key]:
            stats['mask divisions']+=1
            q,r=divmod(F,p)
            if r==0 and q.bit_count()==b and exact_mask_product(p,q,n,h,d):
                failures.append((a,b,h,d,points(p),points(q)))


def main():
    for a,b,h,d in ((4,5,4,14),(4,7,6,20)):
        exc=[]
        inspect(a,b,d-h,{},Counter(),exc)
        assert any(y[2:4]==(h,d) for y in exc)
        print('Non-square positive control:',a,b,h,d,flush=True)
    total=Counter();groups=0
    for a in range(4,49,2):
        while os.getloadavg()[0]>18:time.sleep(3)
        cache={}; stats=Counter(); fail=[]
        for delta in range(a,a*a-2,a):
            inspect(a,a,delta,cache,stats,fail)
        assert not fail,fail
        print('square',a,'addresses',stats['addresses'],'factor groups',len(cache),'mask divisions',stats['mask divisions'],flush=True)
        total.update(stats)
        groups+=len(cache)
    print('All even squares 4..48:',dict(total),'factor groups:',groups,flush=True)


if __name__=='__main__':main()
