"""Exact self-sum martingales for translated templates in cyclic and vector towers."""
import json,random
from collections import Counter
from itertools import combinations_with_replacement

def add(a,b,orders):
    if not orders:return 0
    n=1;h=0
    for t in orders:
        h+=((a//n+b//n)%t)*n;n*=t
    return h
def run(primes,cyclic,shape,seed):
    rng=random.Random(seed);parents=[0];Q=1;orders=[];rp=[1];records=[]
    for j,p in enumerate(primes):
        n=p*p
        if shape=='quadratic':tpl=[x+p*(x*x%p) for x in range(p)]
        elif shape=='nonsymmetric':tpl=[x+p*rng.randrange(p) for x in range(p)]
        else:tpl=rng.sample(range(n),p)
        two=lambda a,b:(a+b)%n if cyclic else (a+b)%p+p*((a//p+b//p)%p)
        selfct=Counter(two(a,b) for a in tpl for b in tpl)
        K=max(selfct.values());next_=[]
        for a in parents:
            trans=rng.randrange(n)
            next_ += [a+Q*two(z,trans) for z in tpl]
        newQ=Q*n;ro=[0]*newQ
        if cyclic:
            for a,b in combinations_with_replacement(next_,2):ro[(a+b)%newQ]+=1 if a==b else 2
        else:
            for a,b in combinations_with_replacement(next_,2):
                z=add(a%Q,b%Q,orders)+Q*two(a//Q,b//Q);ro[z]+=1 if a==b else 2
        worst={};sidon=all(g<=2 for g in selfct.values()) and all(
            selfct[two(a,a)]==1 for a in tpl)
        for h,m in enumerate(rp):
            levels=ro[h::Q]
            assert sum(levels)==n*m
            square=sum((r-m)**2 for r in levels)
            if m and m<p:assert square>0
            if m and m<p:worst[m]=min(worst.get(m,square),square)
        records.append(dict(p=p,template_peak=K,Sidon=sidon,group=newQ,points=len(next_),covered=sum(v>0 for v in ro),
                            peak=max(ro),minimum_variance_times_order=worst))
        parents=next_;Q=newQ;rp=ro;orders.extend([p,p])
    return dict(model='cyclic' if cyclic else 'vector',shape=shape,seed=seed,levels=records)
if __name__=='__main__':
    for cyclic in (False,True):
        for shape in ('quadratic','nonsymmetric','unconstrained'):
            for seed in (211,224):
                print(json.dumps(run((3,5,7,11),cyclic,shape,seed),separators=(',',':')),flush=True)
