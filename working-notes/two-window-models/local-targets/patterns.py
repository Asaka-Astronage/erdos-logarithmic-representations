"""Integer checks for the reflected five-point construction."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random


def normalize(points):
    points = sorted(points)
    return tuple(x-points[0] for x in points)


def patterns(h):
    return [(0,)+t for t in combinations(range(1,h+1),4) if t[0]<t[-1]-t[-2]]


def span_minima(h):
    seq = [0,1,2,3]
    while seq[-1] <= h:
        seq.append(seq[-1]+seq[-3])
    return [x for x in seq if x<=h]


def sidon_indices(count):
    marks = [0]
    sums = {0}
    while len(marks) < count:
        v = marks[-1]+1
        while any(v+x in sums for x in marks):
            v += 1
        sums.update(v+x for x in marks)
        sums.add(2*v)
        marks.append(v)
    return marks


def upper(points):
    return Counter(a+b for a,b in combinations(points,2))


def small_orientation():
    for h in (5,6,8,10,14):
        dictionary = set(patterns(h))
        max_size = 0
        admissible = 0
        for mask in range(1 << (h+1)):
            low = [x for x in range(h+1) if mask >> x & 1]
            safe = all(normalize(-x for x in five) not in dictionary
                       for five in combinations(low,5))
            recurrence = all(low[i]-low[i-1] >= low[i-3]-low[0]
                             for i in range(4,len(low)))
            assert recurrence == safe
            if safe:
                admissible += 1
                max_size = max(max_size,len(low))
        assert max_size == len(span_minima(h))
        print('orientation',h,'blocks',len(dictionary),'low subsets',1<<(h+1),
              'allowed',admissible,'exact max',max_size)
    for h in (1000,10**6,10**9):
        H = 4*h
        t = len(span_minima(h))
        bound = comb(12*t+1,2)
        print('H=4h, h',h,'T(h)',t,'count bound including diagonal',bound,
              'forced holes >=',max(0,H-bound))


def signed_shape_check():
    """All prefix subsets of [0,9]: verify the shape–difference second moment."""
    for mask in range(1<<10):
        A = [x for x in range(10) if mask >> x & 1]
        counts = Counter(normalize(row) for row in combinations(A,5))
        diffs = Counter(b-a for a,b in combinations(A,2))
        assert sum(r*r for r in counts.values()) == comb(len(A),5)+2*sum(
            comb(d,5) for d in diffs.values())
    print('shape second moments: 1024 prefix subsets')


def build_toy():
    h, H, G = 6,128,512
    rows = patterns(h)
    tags = sidon_indices(len(rows)+1)
    ends = [-119,-96,-65,-33]
    assert len({sum(v) for v in combinations_with_replacement(ends,3)}) == comb(len(ends)+2,3)
    core = ends+[t*G+x for t,row in zip(tags[1:],rows) for x in row]
    p = 31
    step = (max(core)-min(core))//p + 3
    sparse = [(2*p*i+i**2%p)*step for i in range(p)]
    L = 100*(max(sparse)+max(core)+H)
    Y0 = [2*L+x for x in core]
    Z = [5*L//2+x for x in sparse]
    return L,h,H,Y0,Z


def test_toy():
    L,h,H,Y0,Z = build_toy()
    Y = Y0+Z
    u = upper(Y)
    assert max(u.values())<=4 and max((v for n,v in u.items() if 2*L<=n<4*L),default=0)<=1
    print('integer toy',L,'high size',len(Y),'global peak',max(u.values()),
          'I2 peak',max((v for n,v in u.items() if 2*L<=n<4*L),default=0))
    position = L-3*H
    base = set(Y)
    for five in combinations(range(position,position+h+1),5):
        added = Counter(x+y for x in five for y in Y)
        violates = five[1]-five[0] > five[-1]-five[-2]
        assert (max(added.values()) == 5) == violates
        if violates:
            assert any(2*L<=n<4*L and v==5 for n,v in added.items())
    near = [2*L-i for i in (1,2,4,8,16,32,64,92,128,131,261,355)]
    targets = sorted(set(near+[L,L+1,L+17,5*L//4,3*L//2,7*L//4]))
    rng = Random(9)
    # Enumerate all small test sets of these targets, then verify every sum in Z.
    def extend(goals):
        X = []
        for s in sorted(goals, reverse=True):
            if any(s-a in base or (s-a!=a and s-a in X) for a in X):
                continue
            candidates = [(s-y,) for y in Y0 if 0<=s-y<L]
            if s < 2*L-1:
                lo,hi = s-L+1,(s-1)//2
                if lo<=hi:
                    sample = range(lo,hi+1) if hi-lo<=160 else rng.sample(range(lo,hi+1),160)
                    candidates.extend((a,s-a) for a in sample)
            for pair in candidates:
                new = list(set(X)|set(pair))
                self_sums = upper(new)
                mixed = Counter(a+y for a in new for y in Y)
                local = self_sums+mixed
                if any(v+u[n]>4 for n,v in local.items()):
                    continue
                if any(local[q]>1 for q in goals):
                    continue
                if local[s]==1:
                    X = new
                    break
            else:
                return None
        combined = upper(sorted(set(Y)|set(X)))
        assert max(combined.values())<=4 and all(combined[s]==1 for s in goals)
        return X
    for k in (1,2,3,4):
        total = success = 0
        largest = 0
        for goals in combinations(targets,k):
            total += 1
            x = extend(goals)
            if x is not None:
                success += 1
                largest=max(largest,len(x))
        print('toy sample targets',len(targets),'k',k,'all subsets',total,'witnesses',success,
              'largest low witness',largest)


if __name__ == '__main__':
    small_orientation()
    signed_shape_check()
    test_toy()
