"""Enumerate square-cell assignments, exact bad witnesses, and conditional moment expansions."""
from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
import json


def pairs_for(universe):
    pairs = defaultdict(list)
    for a, b in combinations(sorted(universe), 2):
        pairs[a+b].append((a,b))
    return pairs


def forbidden(universe, g):
    edges = []
    for m, pairs in pairs_for(universe).items():
        for chosen in combinations(pairs,g+1):
            verts = frozenset(x for ab in chosen for x in ab)
            edges.append((verts, frozenset(b for a,b in chosen)))
        if m%2==0 and m//2 in universe:
            for chosen in combinations(pairs,g):
                verts = frozenset(x for ab in chosen for x in ab) | {m//2}
                edges.append((verts, frozenset([m//2])))
    return edges


def check(cells, g, fixed, targets):
    universe=set().union(*map(set,cells))
    edges=forbidden(universe,g)
    assert len({w for w,_ in edges})==len(edges)
    prs=pairs_for(universe)
    tests=[(x,y) for n in targets for x,y in prs[n]]
    weights={x:Fraction(1,len(cell)+1) for cell in cells for x in cell}
    for x in cells[0]:weights[x]=int(x==fixed)
    certs=[(edge|{x,y}) for x,y in tests for edge,larger in edges if {x,y}&larger]
    def wt(s):
        p=Fraction(1)
        for x in s:p*=weights[x]
        return p
    first=sum(wt(e) for e in certs)
    second=sum(wt(i|j) for i in certs for j in certs)
    inc=Counter()
    for e in certs:
        for k in range(1,len(e)+1):
            for q in combinations(e,k):inc[frozenset(q)]+=wt(e-set(q))
    deg=max(map(len,certs),default=1)
    extension=max(inc.values(),default=0)
    assert second<=first*(first+2**deg*extension)
    sq=Fraction(); count=0; rich=0; max_actual=0; deleted=0
    for tail in product(*[(None,)+c for c in cells[1:]]):
        S=set(tail)-{None}
        if fixed is not None:S.add(fixed)
        bad=[(v,p) for v,p in edges if v<=S]
        lost=set().union(*(p for _,p in bad))
        surv=S-lost
        cnt=Counter(a+b for a in surv for b in surv)
        assert max(cnt.values(),default=0)<=2*g
        obs=sum(c<=S for c in certs)
        casualties=sum({x,y}<=S and bool({x,y}&lost) for x,y in tests)
        assert casualties<=obs
        sq+=obs**2;count+=1;rich+=bool(bad);deleted+=casualties
        max_actual=max(max_actual,obs)
    assert sq/count<=second
    return dict(g=g,condition=fixed,realizations=count,rich_cases=rich,
                certificates=len(certs),max_actual=max_actual,deleted_target_pairs=deleted,
                exact_second_moment=str(sq/count),product_weight_bound=str(second))


if __name__=='__main__':
    for g,cells in [(1,[(1,2),(4,6),(9,12),(16,18),(25,26),(36,38)]),
                    (2,[(1,2),(4,8),(9,10),(16,18),(25,32),(36,40),(49,50)])]:
        for val in [None,*cells[0]]:
            print(json.dumps(check(cells,g,val,list(range(22,45)))),flush=True)
