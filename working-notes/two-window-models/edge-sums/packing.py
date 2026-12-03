"""Verify the finite difference-packing certificate and its two-window geometry."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from check import coarse_basis, pair_counts


def verify(edges, h):
    if not edges:
        return
    labels = {sum(e): e for e in edges}
    assert len(labels) == len(edges)
    y = sorted(labels)
    size, width = len(y), y[-1]-y[0]+1
    degrees = Counter(v for edge in edges for v in edge)
    wedges = sum(comb(k,2) for k in degrees.values())
    assert comb(max(degrees.values())+3,4) <= 4*width-3
    d = Counter()
    independent = Counter()
    for x, z in combinations(y,2):
        d[z-x] += 1
        if set(labels[x]).isdisjoint(labels[z]):
            independent[z-x] += 1
    assert max(independent.values(), default=0) <= 1
    excess = sum(n-1 for n in d.values())
    assert excess <= wedges
    sq = h*size + 2*sum((h-j)*v for j,v in d.items() if j < h)
    assert h*h*size**2 <= (width+h-1)*sq
    assert sq <= h*size + h*(h-1) + 2*h*wedges
    return excess, wedges


def small():
    # Include very distant vertices whose edge labels can still fall close together.
    for b in ((0, 1, 5, 25, 125), (-625, 0, 5, 25, 125)):
        four = list(combinations_with_replacement(b,4))
        assert len({sum(t) for t in four}) == len(four)
        complete = tuple(combinations(b,2))
        maximum = 0
        for mask in range(1,1 << len(complete)):
            edges = [edge for i,edge in enumerate(complete) if mask >> i & 1]
            excess, wedges = verify(edges, 7)
            maximum = max(maximum, excess)
        print('all nonempty subgraphs', b, 2**len(complete)-1, 'max excess', maximum)
    for p in (5,11,19,31):
        b = coarse_basis(p)
        edges = list(combinations(b,2))
        full = verify(edges, 4*p*p)
        assert full == ((p-3)*comb(p,2), (p-2)*comb(p,2))
        print('B4 edges', p, len(edges), 'excess,wedges', *full)


def count_profile(length):
    # 355/113 in place of pi, to keep the illustrative quantile set integer-exact.
    points = sorted({355*j*j//1808 for j in range(isqrt(4*length*1808//355)+2)
                     if length <= 355*j*j//1808 < 4*length})
    width = 3*length
    active = [y for y in points if 2*y < 5*length]
    partners = [y for y in points if 2*y < 3*length]
    diffs = Counter(v-u for u,v in combinations(points,2))
    excess = sum(n-1 for n in diffs.values())
    h = max(1,length//32)
    window_sum = h*len(points)+2*sum((h-j)*v for j,v in diffs.items() if j<h)
    assert h*h*len(points)**2 <= (width+h-1)*window_sum
    u = pair_counts(points)
    assert all(2*length <= y+z < 4*length for y in active for z in partners)
    print('profile control: L, all, active, partners, excess, maxU', length,
          len(points), len(active), len(partners), excess, max(u.values()))


def formal_census():
    vertices = (0,1,2,3,4,5)
    possible = tuple(combinations(vertices,2))
    tested = active = mixed = 0
    maximum = 0
    for mask in range(1,1 << len(possible)):
        edges = {e for i,e in enumerate(possible) if mask >> i & 1}
        labels = {sum(e): e for e in edges}
        if len(labels) != len(edges):
            continue
        groups = defaultdict(Counter)
        neigh = {i: set() for i in vertices}
        for a,b in edges:
            neigh[a].add(b)
            neigh[b].add(a)
        for x,y in combinations(sorted(labels),2):
            low,high = set(labels[x]),set(labels[y])
            sig = (tuple(sorted(high-low)),tuple(sorted(low-high)))
            groups[y-x][sig] += 1
        excess = sum(sum(row.values())-1 for row in groups.values())
        physical = sum(len(row)-1 for row in groups.values())
        formal = sum(max(0,len(neigh[i]&neigh[j])-1) for i,j in possible)
        target_types = defaultdict(set)
        for x,y in combinations_with_replacement(sorted(labels),2):
            target_types[x+y].add(tuple(sorted(labels[x]+labels[y])))
        nonformal_targets = sum(len(types) > 1 for types in target_types.values())
        assert physical <= 20*nonformal_targets
        assert physical+formal == excess
        tested += 1
        active += physical > 0
        mixed += formal > 0 and physical > 0
        maximum = max(maximum,physical)
    print('disjoint label census, nonformal excess positive, both positive, max', tested,active,mixed,maximum)


def three_coordinates(p):
    radix = 4*p*p+1
    length = radix**3
    marks = [2*p*i + i*i % p for i in range(p)]
    y = sorted(length + x + radix*z + radix*radix*w
               for x in marks for z in marks for w in marks)
    assert 2*max(y) < 3*length
    hist = Counter(pair_counts(y).values())
    pairs = comb(p,2)
    assert hist == {1: 3*p*p*pairs, 2: 3*p*pairs*pairs, 4: pairs**3}
    gaps = Counter(b-a for a,b in combinations(y,2))
    assert max(gaps.values()) == p*p and min(gaps) > p
    print('three coordinates', p,len(y),hist[1],hist[2],hist[4],max(gaps.values()))


if __name__ == '__main__':
    small()
    formal_census()
    for p in (3,5,7,11):
        three_coordinates(p)
    for length in (1024,4096,16384,65536):
        count_profile(length)
