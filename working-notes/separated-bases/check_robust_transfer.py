"""Check heavy targets, two-sided packing and permutation transpositions on small Singer lifts."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import ceil
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'20261130-0256_et_exc_r2'))
from check_geometry import make


def incidence(p, perm, m, s):
    x=m*m
    old={r+m*((z+h)%m) for r,h in zip(p,perm) for z in p}
    fibers=defaultdict(list)
    ordinary=defaultdict(list)
    for a in old:
        for b in s:
            ordinary[a+b].append((a,b))
            fibers[(a+b)%x].append((a,b))
    return old,fibers,ordinary


def inspect(q,deg,limit=None):
    m,raw,_,_=make(q,deg,301130)
    p=sorted(raw)
    d=(m-1).bit_length()-1
    _,raw2,_,_=make(2,d,301130)
    s=sorted(raw2)
    data={}
    bounds={}
    comparisons=costs=0
    for idx,perm in enumerate(permutations(p)):
        if limit and idx>=limit:break
        old,cyc,ordinary=incidence(p,perm,m,s)
        pop={}
        for t in range(2,5):
            full=[(n,edges) for n,edges in sorted(ordinary.items()) if len(edges)>=t]
            cyc_ct=sum(len(e)>=t for e in cyc.values())
            assert sum(len(e)>=ceil(t/2) for e in ordinary.values())>=cyc_ct
            # Give each qualifying ordinary fiber a single t-pair witness.
            charge=Counter()
            used_a=set();used_b=set();packed=0
            for n,edges in full:
                for a,b in edges[:t]:
                    charge[0,a]+=1
                    charge[1,b]+=1
                free=[(a,b) for a,b in edges if a not in used_a and b not in used_b]
                if len(free)>=t:
                    for a,b in free[:t]:
                        used_a.add(a);used_b.add(b)
                    packed+=1
            assert max(charge.values(),default=0)<=max(len(s),len(old))
            assert all(sum(a not in used_a and b not in used_b for a,b in e)<t for _,e in full)
            assert len(full)<=t*packed*(len(old)+len(s))
            pop[t]=cyc_ct
            bounds.setdefault(t,[]).append((len(full),packed))
            costs+=len(full)
        data[perm]=pop
    for perm,counts in data.items():
        for a,b in combinations(range(len(p)),2):
            alt=list(perm);alt[a],alt[b]=alt[b],alt[a]
            other=data.get(tuple(alt))
            if other is None:continue
            for t,z in counts.items():
                assert abs(z-other[t])<=4*len(p)*len(s)
                comparisons+=1
    print('q',q**deg,'L',m,'permutations',len(data),'threshold,ordinary range,packing range',
          [(t,min(x for x,y in v),max(x for x,y in v),min(y for x,y in v),max(y for x,y in v)) for t,v in bounds.items()],
          'bounded differences',comparisons,'charged ordinary targets',costs)


if __name__=='__main__':
    for q,deg,lim in [(2,1,None),(3,1,None),(2,2,20)]:
        inspect(q,deg,lim)
