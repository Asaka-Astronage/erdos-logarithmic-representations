"""Integer witnesses for the two-window construction. Standard library only."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from bands import PARAMS

def prime_after(n):
    p = n + 1
    while any(p % d == 0 for d in range(2,isqrt(p)+1)):
        p += 1
    return p

def sidon(i,p):
    return 2*p*i+i*i%p

def codes(n):
    p = prime_after(max(8,n))
    return [sum(pow(i,j,p)*(16*p)**(j-1) for j in range(1,9)) for i in range(1,n+1)]

def make(m,H,N,B,g,inner,tail_width):
    # Core is indexed by distances N-H+1,...,N from 2L, D=2L-B.
    assert 0 < B < N-H+1
    core = range(N-H+1,N+1)
    edges = [(u,v) for u,v in combinations(range(1,N+1),2) if (u-v)%m == 0]
    anchor_count = 4*H*(g+1)+3*len(edges)
    tags = [u*(100*(tail_width+N+1)) for u in codes(len(edges)+anchor_count)]
    # A dilated small inner Sidon set makes every pair enumerable in this check.
    scale = 10*(max(tags)+N+tail_width+1)
    radix = 10*inner**2*scale
    L = PARAMS[0]*g*g*radix
    b,r,t,f = (v*g*g*radix for v in PARAMS[1:])
    p = prime_after(2*g)
    digits = [sidon(i,p) for i in range(2*g)]
    inner_set = [scale*sidon(i,inner) for i in range(inner)]
    shifts = [t]+[t+radix*(digits[g+i]-digits[i]) for i in range(g)]
    Y = {2*L-B}
    below = {}
    for i in range(g):
        for u in inner_set:
            y = b+radix*digits[i]+u
            Y.update((y,y+shifts[i+1]))
            below[y] = shifts[i+1]
    rows = []
    for h in core:
        rows.extend((2*L-h+shift,4) for shift in shifts)
    graph = {}
    for ei,(u,v) in enumerate(edges):
        n = f+tags[ei]
        graph[n] = (L-u,L-v)
        Y.update((n-(L-u),n-(L-v)))
        rows.append((n,3))
    labels = iter(tags[len(edges):])
    for n,need in rows:
        for _ in range(need):
            a = r+next(labels)
            below[a] = t
            Y.update((a,a+t,n-a))
    hh = Counter(a+b for a,b in combinations(Y,2))
    assert max(hh.values()) == 4
    assert all(hh[n]==target for n,target in rows)
    assert set(below) == {y for y in Y if y <= 2*L-min(core)}
    for y,d in below.items():
        assert y+d in Y
        assert all(hh[2*L-h+d]==4 for h in core)
    return L,Y,hh,graph

def outcome(m,H,N,B,g,inner,width):
    L,Y,hh,edges = make(m,H,N,B,g,inner,width)
    top = set(range(B))
    tail = [L-u for u in range(1,width+1)]
    # Max over every subset with at most one point per residue in the tail.
    active = Counter()
    colors = defaultdict(set)
    for x in top:
        active.update(x+y for y in Y if 2*L <= x+y < 4*L)
    for x in tail:
        for y in Y:
            if 2*L <= x+y < 4*L:
                colors[x+y].add(x%m)
    touched = set(active)|set(colors)
    peak = max(hh[n]+active[n]+len(colors[n]) for n in touched)
    assert peak <= 4
    assert all(hh[n]+sum(n-x in Y for x in pair)==5 for n,pair in edges.items())
    mask_all = (1<<H)-1
    core = [2*L-u for u in range(N-H+1,N+1)]
    masks = set()
    witnesses = {}
    # Exact graph restriction. This selects every possible tail for a global X.
    for size in range(m+1):
        for xs in combinations(range(1,N+1),size):
            if len({x%m for x in xs}) != size:
                continue
            sums = {2*L-x-y for x,y in combinations_with_replacement(xs,2)}
            mask = sum(1<<i for i,n in enumerate(core) if n in sums)
            masks.add(mask)
            witnesses[mask] = xs
    demands = {s for s in range(mask_all+1) if any(s&mask==s for mask in masks)}
    fail = min((s for s in range(mask_all+1) if s not in demands),key=int.bit_count)
    # Realize every recorded coverage by recounting all high-low and low-low pairs.
    for mask,xs in witnesses.items():
        X = [L-u for u in xs]
        mixed = Counter(x+y for x in X for y in Y)
        assert all(hh[n]+c<=4 for n,c in mixed.items() if 2*L<=n<4*L)
        covered = set(mixed)|{a+b for a,b in combinations_with_replacement(X,2)}
        assert sum(1<<i for i,n in enumerate(core) if n in covered)==mask
    print('m,H,N,B,g,p,width',m,H,N,B,g,inner,width)
    print('points,left,global max,rows of three tested,shadow rows tested',
          len(Y),sum(4*y<5*L for y in Y),max(hh.values()),len(edges),H*(g+1))
    print('near-end maximum on touched second-window rows, rows touched',peak,len(touched))
    print('core demand masks feasible / total, maximum covered, minimum infeasible size, distances',
          len(demands),2**H,max(s.bit_count() for s in masks),fail.bit_count(),
          [2*L-n for i,n in enumerate(core) if fail>>i&1])
    print('L decimal digits, sqrt-density normalization was dilated:',len(str(L)))
    assert max(s.bit_count() for s in masks)<=comb(m+1,2)

if __name__=='__main__':
    outcome(3,8,14,4,2,7,24)
    outcome(4,12,20,6,3,11,34)
