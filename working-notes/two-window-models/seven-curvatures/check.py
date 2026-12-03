"""Integer sums, actual moving cuts, and the graph of pairs that hit a three-pair row."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from fractions import Fraction


CENTRES = (865, 696, 1135, 1304, 2475, 1438, 1902, 1618, 1722)


def check_centres():
    by_sum = defaultdict(list)
    for a, b in combinations_with_replacement(sorted(CENTRES), 2):
        by_sum[a+b].append((a, b))
    repeated = {n: ab for n, ab in by_sum.items() if len(ab) > 1}
    assert repeated == {2000: [(696, 1304), (865, 1135)],
                        3340: [(865, 2475), (1438, 1902), (1618, 1722)]}
    keys = sorted(by_sum)
    assert min(b-a for a, b in zip(keys, keys[1:])) >= 8
    assert min(abs(a-b) for a in keys for b in CENTRES) >= 8
    assert [(a,b) for a,b in combinations(sorted(CENTRES),2)
            if abs(b-a-1340) < 4] == [(1135,2475)]
    print("macro centres", CENTRES, "repeated sums", repeated)


def pair_counts(points):
    return Counter(x+y for x, y in combinations(sorted(points), 2))


def bands(p, scale):
    assert p > 3 and all(p % d for d in range(2, isqrt(p)+1))
    z = [4*p*i + (scale*i*i+p//2) % p for i in range(p)]
    v = [4*p*k + (2*scale*k*k+p//2) % p for k in range(p) if 4*k < p]
    left = [i for i in range(p) if 18*p <= 100*i <= 27*p]
    right = [i for i in range(p) if 30*p <= 100*i <= 46*p]
    marked = set(left+right)
    inner = [[z[i] for i in sorted(marked)], z, z, z, v,
             [z[i] for i in range(p) if i not in marked], v, z, v]
    width = 8*p*p
    points = {c*width+y for c, offsets in zip(CENTRES, inner) for y in offsets}
    return width, z, v, left, right, points


def geometry(p, scale):
    width, z, v, left, right, points = bands(p, scale)
    marked = set(left+right)
    mixed = defaultdict(list)
    for i, u in enumerate(z):
        for k, w in enumerate(v):
            mixed[u+w].append((i,k))
    assert max(map(len, mixed.values())) <= 2
    three = {q for q, reps in mixed.items()
             if len(reps) == 2 and sum(i in marked for i,k in reps) == 1}
    plus = {z[i]+z[j]: (i,j) for i in left for j in right}
    assert len(plus) == len(left)*len(right)
    by_diff = defaultdict(list)
    for i,u in enumerate(z):
        for k,w in enumerate(v):
            by_diff[w-u].append((i,k))
    assert max(map(len, by_diff.values())) <= 2
    left_set, right_set = set(left), set(right)
    doubles = {}
    for d, reps in by_diff.items():
        if len(reps) != 2:
            continue
        (i,k), (j,l) = sorted(reps)
        if i in left_set and j in right_set:
            assert 4*k == 3*i-j and 4*l == 3*j-i
            doubles[d] = (i,j)
    assert len(set(doubles.values())) == len(doubles)
    return (width,z,v,left,right,points), plus, three, doubles, mixed


def seeds(data, plus, three, doubles):
    width,z,v,left,right,points = data
    # A seed shares a real low point at a four-pair s and at f=s+d.
    seeds_found = []
    by_index = defaultdict(list)
    for d,pair in doubles.items():
        for i in pair:
            by_index[i].append(d)
    for s, ij in plus.items():
        for i in ij:
            for d in by_index[i]:
                if s+d in three:
                    seeds_found.append((s,d,s+d))
    # A shared low is unique at f, so these are distinct coloured triangles.
    assert len(set(seeds_found)) == len(seeds_found)
    used = [set() for _ in range(3)]
    matching = 0
    for triple in sorted(seeds_found):
        if any(x in seen for x,seen in zip(triple,used)):
            continue
        for x,seen in zip(triple,used):
            seen.add(x)
        matching += 1
    return len(seeds_found), matching


def explicit_choices(s, width, z, left, right, high, high_counts, failed_pairs):
    cut = s//2+1
    eligible = [(i,j) for i in left for j in right]
    rows = {n: c for n,c in high_counts.items() if 2*cut <= n < 4*cut and c <= 3}
    # Zero or one high pair could still be violated after four new lows.
    masks = {}
    for centre in (1135,1304):
        for i in left+right:
            y = centre*width+z[i]
            low = s-y
            masks[centre,i] = {low+t for t in high if 2*cut <= low+t < 4*cut}
    failures = 0
    for (i,j),(k,l) in product(eligible, repeat=2):
        sets = [masks[1135,i],masks[1135,j],masks[1304,k],masks[1304,l]]
        mixed = Counter(n for hits in sets for n in hits)
        assert max(mixed.values(),default=0) <= 2
        fail = any(rows.get(n) == 3 and m > 1 for n,m in mixed.items())
        assert fail == ((i,j) in failed_pairs)
        failures += fail
    return failures


def run(p, scale, full=False):
    data, plus, three, doubles, mixed = geometry(p, scale)
    width,z,v,left,right,points = data
    old = pair_counts(points)
    assert max(old.values()) == 4
    assert min(b-a for a,b in zip(sorted(points),sorted(points)[1:])) >= 3*p
    global_diffs = Counter(b-a for a,b in combinations(sorted(points),2))
    assert all(global_diffs[1340*width+d] == 2 for d in doubles)
    assert all(old[2000*width+s] == 4 for s in plus)
    assert all(old[3340*width+f] == 4 for f in three)
    # The seven high bands stay fixed for the entire true target set.
    cuts = [s//2+1 for s in (2000*width+min(plus),2000*width+max(plus))]
    high = {y for y in points if cuts[0] <= y < 4*cuts[0]}
    assert high == {y for y in points if cuts[1] <= y < 4*cuts[1]}
    assert min(high) >= max(cuts) and max(high) < 4*min(cuts)
    high_counts = pair_counts(high)
    assert {n for n,c in high_counts.items() if c == 3} == {3340*width+f for f in three}
    assert all(old[n] == 4 for n,c in high_counts.items() if c == 3)
    worst_rank = 1+sum(count > 2 for count in global_diffs.values())
    base_pairs = len(plus)
    edges = {s: {ij for d,ij in doubles.items() if s+d in three} for s in plus}
    edge_counts = [len(e) for e in edges.values()]
    assert all(all((i+j)%4 == 0 for i,j in e) for e in edges.values())
    free = sum((i+j)%4 != 0 for i,j in product(left,right))
    assert max(edge_counts) <= base_pairs-free
    exact_fails = sum(edge_counts)*base_pairs
    if full:
        explicit = sum(explicit_choices(2000*width+s,width,z,left,right,high,
                                        high_counts,edges[s]) for s in plus)
        assert explicit == exact_fails
        # Independent all-pairs check of chosen X union Y on one example per s.
        for off,ij in plus.items():
            s = 2000*width+off
            chosen = next(iter(sorted(edges[off])), ij)
            roots = [1135*width+z[t] for t in chosen] + [1304*width+z[t] for t in ij]
            lows = {s-y for y in roots}
            combined = pair_counts(high | lows)
            assert len(lows) == 4 and combined[s] == 4
            assert all(combined[n] <= 4 for n in combined if 2*(s//2+1) <= n < 4*(s//2+1)
                       and high_counts[n] <= 2)
            assert any(combined[n] > 4 for n,c in high_counts.items() if c == 3) == bool(edges[off])
    seed_count,matching = seeds(data,plus,three,doubles)
    print(p, scale, len(points), len(plus), len(three), len(doubles), seed_count, matching,
          sum(edge_counts), sum(e>0 for e in edge_counts), max(edge_counts), worst_rank,
          exact_fails, base_pairs**3, Fraction(free,base_pairs), "full" if full else "formula")


if __name__ == "__main__":
    check_centres()
    print("p lambda |P| |S| |F| |D| actual-seeds disjoint-seeds triangles s-with-edge max-edges rank-at-least failed-four all-four guaranteed-safe")
    for prime in (19,23,31,43,67,101,151,251):
        # Use one deterministic finite choice maximising the number of shared-low seeds.
        choices = sorted(set((1,2,3,5,7,prime//3,prime//2)))
        def score(t):
            data, plus, three, doubles, _ = geometry(prime,t)
            return seeds(data,plus,three,doubles)[0]
        scale = max(choices,key=score)
        run(prime,scale,full=prime <= 43)
