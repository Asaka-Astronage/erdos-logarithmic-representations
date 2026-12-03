"""Enumerate labelled endpoint choices, actual degree-two forests, and tilted edge bounds."""
from collections import Counter
from itertools import product,combinations
from math import exp
from random import Random
from argparse import ArgumentParser

parser=ArgumentParser()
parser.add_argument("--divisor",type=int,choices=(4,64),default=4)
divisor=parser.parse_args().divisor

def interval(h):
    left=(h+divisor-1)//divisor
    return range(left,h-left+1)

rng=Random(2110)
models=assign=joins=paths=cycles=parallel=0
for holes in ((9,13,17),(10,14,18),(11,15,19),(10,11,12,13),(8,10,12,14),(16,20,24)):
    dom={h:interval(h) for h in holes}
    for n in range(min(holes)-2,max(holes)+3):
        B=set(rng.sample(range(2,25),6));t=.37;models+=1
        wt={}
        for h in holes:
            wt[h]=[exp(t*((n-x in B)+(n-(h-x) in B))) for x in dom[h]]
            mass=sum(wt[h]);wt[h]=[v/mass for v in wt[h]]
        for i,j in combinations(holes,2):
            def edge(x,y):return any(a+b==n for a in (x,i-x) for b in (y,j-y))
            raw=4/len(dom[j])
            active=sum(w for x,w in zip(dom[i],wt[i]) if x in B or i-x in B)
            exact=sum(w*v for x,w in zip(dom[i],wt[i]) for y,v in zip(dom[j],wt[j]) if edge(x,y))
            assert exact<=raw*(exp(t)+exp(2*t)*active)+1e-10
            joins+=1
        for values in product(*(dom[h] for h in holes)):
            assign+=1
            origin={}
            for h,x in zip(holes,values):
                for y in (x,h-x):
                    if y not in B:origin.setdefault(y,h)
            graph=Counter()
            for x,a in origin.items():
                y=n-x
                if x<y and y in origin and a!=origin[y]:
                    graph[tuple(sorted((a,origin[y])))]+=1
            adj={h:[] for h in holes}
            for (i,j),w in graph.items():
                adj[i].extend([j]*w);adj[j].extend([i]*w)
                if w==2:assert i+j==2*n;parallel+=1
            assert all(len(v)<=2 for v in adj.values())
            unseen={h for h in holes if adj[h]}
            while unseen:
                todo=[next(iter(unseen))];some=set()
                while todo:
                    h=todo.pop()
                    if h in some:continue
                    some.add(h);todo.extend(adj[h])
                unseen-=some
                edges=sum(len(adj[h]) for h in some)//2
                assert edges==len(some)-1 or edges==len(some)
                if edges==len(some)-1:paths+=1
                elif len(some)>2:cycles+=1
print('models, endpoint assignments, tilted edge checks, path components, cycles>=3, parallel pairs',
      models,assign,joins,paths,cycles,parallel)
for rr in (3,4,5,6):
    n=1000
    x=[280+2**j for j in range(rr)]
    holes=[x[i]+n-x[i-1] for i in range(rr)]
    assert len(set(holes))==rr
    ends=[{x[i],n-x[i-1]} for i in range(rr)]
    assert all(all(y in interval(h) for y in z) for h,z in zip(holes,ends))
    edges={(i,j) for i,j in combinations(range(rr),2) if any(a+b==n for a in ends[i] for b in ends[j])}
    assert len(edges)==rr and all(sum(i in k for k in edges)==2 for i in range(rr))
print('Explicit disjoint-value true cycles at target 1000 of lengths 3,4,5,6')
