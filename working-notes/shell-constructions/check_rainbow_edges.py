"""Exhaust equal-sum matching hypergraphs and their links, including all induced subsets."""
from collections import Counter
from itertools import combinations
import json
import math
import random


def hypergraph(N,k):
    edges=set()
    by_target={}
    for n in range(1,2*N):
        m=[(x,n-x) for x in range(N) if x<n-x<N]
        by_target[n]=m
        for matching in combinations(m,k):
            e=tuple(sorted(x for pair in matching for x in pair))
            assert len(e)==2*k and e not in edges and sum(e)==k*n
            edges.add(e)
    return edges,by_target


def inspect(N,k,exhaust):
    edges,by_target=hypergraph(N,k)
    links=[Counter() for _ in range(2*k+1)]
    for e in edges:
        for j in range(2,2*k+1):
            for u in combinations(e,j):links[j][u]+=1
    degrees={}
    for j in range(2,2*k+1):
        peak=max(links[j].values(),default=0)
        no_full=2*N*math.comb(N,k-j) if j<=k else 0
        pinned=math.comb(j,2)*math.comb(N,k-(j+1)//2)
        assert peak<=no_full+pinned
        degrees[j]=peak
    rng=random.Random(7710+N+k)
    total=1<<N if exhaust else 160
    for i in range(total):
        mask=i if exhaust else rng.getrandbits(N)
        s={x for x in range(N) if mask>>x&1}
        strictly=[sum(a in s and b in s for a,b in m) for m in by_target.values()]
        actual=sum(all(x in s for x in e) for e in edges)
        assert actual==sum(math.comb(z,k) for z in strictly)
        assert actual>=2*N*math.comb(math.comb(len(s),2)//(2*N),k)
        assert (actual==0)==(max(strictly,default=0)<k)
    return dict(N=N,k=k,edges=len(edges),max_codegrees=degrees,induced_sets=total)


if __name__=='__main__':
    for n,k,ex in ((8,2,True),(10,2,True),(11,3,True),(12,4,True),
                   (17,2,False),(21,3,False),(24,4,False),(27,5,False)):
        print(json.dumps(inspect(n,k,ex)),flush=True)
