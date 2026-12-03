"""Check real two-size Singer lifts, blockwise random injections, and low/high incidence identities."""
from collections import Counter,defaultdict
from itertools import combinations,product
from math import ceil,isqrt,sqrt
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'20261130-0256_et_exc_r2'))
from check_geometry import make


def lift0(z,m):
    return {a+m*((a+b)%m) for a in z for b in z}


def split(z,l,k):
    pieces=defaultdict(list)
    for a in sorted(z):pieces[a//l].append(a)
    return [pts[j:j+k] for pts in pieces.values() for j in range(0,len(pts),k)]


def lifted(blocks,labels,m,n,rng):
    z=set()
    for g in blocks:
        p=list(labels)
        if rng is not None:rng.shuffle(p)
        for a,h in zip(g,p):
            z.update(a+m*((h+b)%n) for b in labels)
    return z


def cyclic(a,b,x):
    return Counter((v+w)%x for v in a for w in b)


def run(dl,dh):
    rng=Random(730189)
    top,u0,v0,_=make(2,dl,301130)
    n,u,v,_=make(2,dh,301130)
    m=top**2;x=m*n;l=isqrt(x-1)+1
    ul=lift0(u0,top);vl=lift0(v0,top)
    bu=split(ul,l,len(u));bv=split(vl,l,len(v))
    u=set(u);v=set(v)
    assert all(max(g)-min(g)<l and len(g)<=len(u) for g in bu)
    oldv=lifted(bv,v,m,n,None)
    s=lifted(bu,u,m,n,None)
    mu=Counter(b%m for b in s)
    raw=s
    nr=Counter((a+y)%m for a in ul for y in raw)
    emu=sum(c*c for c in cyclic(list(b%m for b in raw),list(b%m for b in raw),m).values())
    elu=sum(c*c for c in cyclic(ul,ul,m).values())
    assert sum(c*c for c in nr.values())**2<=emu*elu
    kraw=max(cyclic(raw,raw,x).values())
    assert emu<=n*kraw*len(s)**2
    slot={a:i for i,g in enumerate(bu) for a in g}
    tests=target_tests=graph_checks=0
    lows=sorted(nr,key=lambda a:(-nr[a],a))[:10]
    for a in lows:
        rec=[(z,b,(b//m+(z+b%m)//m)%n) for b in s if (z:=(a-b)%m) in ul]
        assert len(rec)==nr[a]
        count=Counter((slot[z],t) for z,b,t in rec)
        graphs=[set() for _ in range(n)]
        multiplicity=[0]*n
        for z,b,t in rec:
            for h,j in product(u,repeat=2):
                k=(t+h+j)%n
                graphs[k].add((z,slot[z],h));multiplicity[k]+=1
        assert sum(multiplicity)==len(rec)*len(u)**2
        assert max(multiplicity)<=2*len(rec)
        byz=Counter(z for z,b,t in rec)
        assert sum(q-len(g) for q,g in zip(multiplicity,graphs))<=len(u)*sum(c*(c-1) for c in byz.values())
        for bi in range(len(bu)):
            ns={t:r for (b,t),r in count.items() if b==bi}
            for h in u:
                deg=[sum(1 for _,B,H in g if (B,H)==(bi,h)) for g in graphs]
                assert sum(r*r for r in deg)<=len(u)*sum(r*r for r in ns.values())+sum(ns.values())**2
                graph_checks+=1
        target_tests+=len(graphs)
    peakmax=winmax=0
    for it in range(9):
        old=lifted(bu,u,m,n,rng)
        assert len(old)==len(ul)*len(u)
        co=cyclic(old,oldv,x);assert len(co)==x
        assert max(co.values())<=max(cyclic(ul,vl,m).values())*max(cyclic(u,v,n).values())
        assert max(cyclic(old,s,x).values())<=max(cyclic(ul,ul,m).values())*max(cyclic(u,u,n).values())
        peakmax=max(peakmax,max(co.values()))
        so=sorted(old);end=0
        for first,a in enumerate(so):
            while end<len(so) and so[end]<a+l:end+=1
            winmax=max(winmax,end-first)
        tests+=1
    print('q_low,q_high',2**dl,2**dh,'M,N,X',m,n,x,'blocks (U,V)',len(bu),len(bv),
          'permuted full cyclic covers',tests,'max mixed',peakmax,'largest old window',winmax,
          'high graphs',target_tests,'block-degree squares',graph_checks)


if __name__=='__main__':
    for a,b in [(1,1),(2,1),(2,2)]:
        run(a,b)
