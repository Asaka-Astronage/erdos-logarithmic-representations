"""Test inverse-rotation intervals, shared ancestors, doubled peaks and deletions."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def fold(y, k, s):
    q = 1 << k
    return y if y < q else (y - q - s) % q


def ancestors(k, shifts):
    top = 1 << (k + len(shifts))
    base = []
    for y in range(top):
        z = y
        for h in reversed(range(len(shifts))):
            z = fold(z, k + h, shifts[h])
        base.append(z)
    return base


def max_peak(points):
    return max(Counter(a+b for a in points for b in points).values(), default=0)


def inspect(k, shifts, picked):
    base = ancestors(k, shifts)
    w = len(shifts)
    assert set(Counter(base).values()) == {1 << w}
    starts = [0] + [y for y in range(1, len(base))
                    if base[y] != base[y-1]+1]
    assert len(starts) <= 2**(w+1)-1
    cells = []
    for lo,hi in zip(starts,starts[1:]+[len(base)]):
        cells.append({base[y] for y in range(lo,hi) if y in picked})
    cnt = Counter(base[y] for y in picked)
    shared = sum(t*(t-1)//2 for t in cnt.values())
    intersections = [c & d for c,d in combinations(cells,2)]
    assert shared == sum(map(len, intersections))
    best = max(intersections, key=len, default=set())
    if best:
        assert max_peak(picked) >= 2*max_peak(best)
    return len(starts), len(best), shared


def check_innovations(j, a, shifts, w):
    low = j-w
    broken = set()
    for h in range(low,j):
        for y in a:
            if 1 << h <= y < 1 << (h+1) and fold(y,h,shifts[h]) not in a:
                broken.add(y)
    bad = []
    roots = set()
    for y in a:
        z=y
        for h in reversed(range(low,j)):
            if z in broken and 1 << h <= z:
                bad.append(y)
                break
            z=fold(z,h,shifts[h])
        else:
            assert z in a
            roots.add(z)
    assert len(bad) <= (1 << (w-1))*len(broken)
    return len(broken), len(bad)


def main():
    rng=Random(61730)
    trials=Counter()
    maxima=defaultdict(int)
    for k,w in ((1,1),(1,2),(1,3),(2,2),(2,3)):
        for s in product(*(range(1 << (k+h)) for h in range(w))):
            n=1 << (k+w)
            chosen = {y for y in range(n) if rng.randrange(2)}
            result=inspect(k,s,chosen)
            trials[k,w]+=1
            maxima[k,w]=max(maxima[k,w],result[0])
    print("all_shift_schedules", [(key, trials[key], maxima[key]) for key in trials])
    # Fully exhaust subsets and schedules on eight points.
    count=0
    for s in product(range(2),range(4)):
        for mask in range(256):
            subset={y for y in range(8) if mask >> y & 1}
            inspect(1,s,subset)
            check_innovations(3,subset,(0,)+s,2)
            count+=1
    print("all_eight_point_pairs", count)
    for j in (6,8,10):
        records=[]
        for _ in range(100):
            s=tuple(rng.randrange(1 << h) for h in range(j))
            a={y for y in range(1 << j) if rng.random()<0.15}
            records.append(check_innovations(j,a,s,j//2))
        print("innovation_samples",j, len(records),max((f/max(1,e) for e,f in records)))


if __name__ == "__main__":
    main()
