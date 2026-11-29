"""Check plateau surplus and level-curve directions in small convex sets."""
from collections import Counter
from itertools import accumulate, combinations_with_replacement, groupby
from math import gcd


def blocks(points):
    """Partition at the left endpoints of new slopes, including the final point once."""
    gaps = [y - x for x, y in zip(points, points[1:])]
    assert gaps == sorted(gaps) and min(gaps) > 0
    parts = []
    idx = []
    start = 0
    for d, entries in groupby(gaps):
        length = sum(1 for _ in entries)
        size = length + (start + length == len(gaps))
        parts.append((points[start], d, size))
        idx.extend([len(parts) - 1] * size)
        start += length
    assert [x + k*d for x,d,size in parts for k in range(size)] == points
    return parts, idx, gaps


def small_convex_checks():
    cases = levels = directions = 0
    for count in range(1,9):
        for gaps in combinations_with_replacement(range(1,7),count):
            pts = [0,*accumulate(gaps)]
            parts, ids, _ = blocks(pts)
            ordered = Counter(a+b for a in pts for b in pts)
            surplus = len(pts)*(len(pts)+1)//2-len(ordered)
            assert surplus >= sum((s-1)*(s-2)//2 for _,_,s in parts)
            for threshold in (2,3,4):
                selected = [i for i,p in enumerate(ids) if parts[p][2]<=threshold]
                indices = {}
                for i in selected:
                    for j in selected:
                        indices.setdefault(pts[i]+pts[j],[]).append((i,j))
                for arr in indices.values():
                    levels += 1
                    slopes = []
                    for (i,j),(k,l) in zip(arr,arr[1:]):
                        dx,dy = k-i,j-l
                        assert dx>0 and dy>0
                        div = gcd(dx,dy)
                        slopes.append((dx//div,dy//div))
                    assert all(v*w<=z*u for (u,v),(w,z) in zip(slopes,slopes[1:]))
                    for (u,v), group in groupby(slopes):
                        length = sum(1 for _ in group)
                        assert length==1 or length*max(u,v)<=threshold
                        directions += length>=2
            cases += 1
    return dict(cases=cases,level_curves=levels,repeated_direction_chains=directions,
                maximum_point=48,thresholds=[2,3,4])


if __name__ == "__main__":
    print(small_convex_checks())
