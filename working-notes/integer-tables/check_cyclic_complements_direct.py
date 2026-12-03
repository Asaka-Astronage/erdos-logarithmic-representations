"""Cross-check all small tiling complements by translated disjoint subsets of a cycle."""
from collections import Counter
from itertools import combinations
from math import lcm
from check_periodic_complements import state_cycles, cyclotomic, zeros_at_root


def primitive(word):
    for d in range(1,len(word)+1):
        if len(word)%d==0 and word==word[:d]*(len(word)//d):
            s=word[:d]
            return min(s[j:]+s[:j] for j in range(d))
    raise AssertionError


def direct(a,r,stats):
    if r%len(a): return set()
    out=set()
    full=(1<<r)-1
    for tail in combinations(range(1,r),r//len(a)-1):
        mask=1+sum(1<<v for v in tail)
        stats['masks tested']+=1
        occupied=0
        for v in a:
            k=v%r
            moved=((mask<<k) | (mask>>(r-k)))&full
            if occupied&moved:break
            occupied|=moved
        else:
            assert occupied==full
            out.add(primitive(tuple((mask>>i)&1 for i in range(r))))
    return out


def main():
    stats=Counter();unused=None
    for t in range(1,10):
        for mask in range(1<<(t-1)):
            a=[0]+[i for i in range(1,t) if mask>>(i-1)&1]+[t]
            cycles={primitive(w) for w in state_cycles(a)}
            tiles=set()
            for r in range(1,19):
                found=direct(a,r,stats)
                assert found=={x for x in cycles if r%len(x)==0},(a,r,found,cycles)
                tiles|=found
            stats['finite integer masks']+=1
            stats['distinct primitive complements of period at most 18']+=len(tiles)
            if cycles:
                exact=lcm(*(len(w) for w in cycles))
                poly=[int(i in a) for i in range(t+1)]
                orders=[d for d in range(2,2*t*t+1) if len(cyclotomic(d))<=len(poly) and zeros_at_root(poly,cyclotomic(d))[1]]
                safe=lcm(*orders)
                assert safe%exact==0
                if safe>exact and unused is None:unused=(a,exact,safe)
    print(dict(stats))
    print('First extra cyclotomic period beyond the common minimal period:',unused)


if __name__=='__main__':main()
