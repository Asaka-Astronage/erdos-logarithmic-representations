"""Check the elementary complementary graphs, including integer carries and tag-zero uniqueness."""
from itertools import combinations_with_replacement
from check_hereditary_basis import minimal


F = {4, 6, 9, 10, 12, 14}
assert {(a+b)%17 for a in F for b in F} == set(range(1,17))


def predicted(p,h):
    inv = pow(h,-1,p)
    return min(h+1,p-h-1,inv,p-inv)


def parents(p):
    m = p*p
    U = {x+p*(x*x%p) for x in range(p)}
    V = {x+p*((-x*x-e)%p) for x in range(p) for e in (0,1)}
    # Any full vertical sumset works for the algebra and the carry tests.
    Z = {p*a for a in minimal(range(p),p)}
    raw = U|V|Z
    table = {17*z+t for t in F for z in raw}
    for t,A in ((1,U),(16,V),(2,Z),(15,Z)):
        table.update(17*z+t for z in A)
    return U,V,table


def check(p):
    U,V,table = parents(p); m=p*p
    cross = [0]*m
    for a in U:
        for b in V:
            cross[(a+b)%m] += 1
    for h in range(1,p):
        counts = cross[h::p]
        assert min(counts)>=1
        assert counts.count(1)==predicted(p,h)
    total = sum(predicted(p,h) for h in range(1,p))
    if p<=43:
        counts = [0]*(17*m)
        for a,b in combinations_with_replacement(sorted(table),2):
            counts[(a+b)%(17*m)] += 1
        assert min(counts)>0
        private = sum(counts[17*((t+1)%m)]==1 for t in range(m) if t%p)
        assert private==total
        print('p, tagged parents, covered residues, private nonvertical tag-zero sums',p,len(table),17*m,private)
    else:
        print('p, private nonvertical mixed sums, fraction',p,total,round(total/m,5))


if __name__=='__main__':
    for p in (7,11,19,31,43,83,179):
        check(p)
