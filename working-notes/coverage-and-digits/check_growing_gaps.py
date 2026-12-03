"""Finite checks for charging discarded points to a separated subset."""
from collections import Counter
from math import isqrt
import json


def example(t):
    width = 2 * t + 1
    return t*t + (t**3 + 13*t + 7) % width


points = [example(t) for t in range(3, 1025)]
for exponent in (0, 1, 2):
    def width(a):
        return max(1, (a.bit_length() // 4) ** exponent)

    kept = []
    parent = {}
    for a in points:
        if not kept or (a - kept[-1]) ** 2 > width(kept[-1])**2 * kept[-1]:
            kept.append(a)
        parent[a] = kept[-1]
    assert all((b-a)**2 > width(a)**2*a for a,b in zip(kept,kept[1:]))
    loads = Counter(parent.values())
    for y, load in loads.items():
        assert load <= 2 + width(y) / 2
    for a,y in parent.items():
        assert (a-y)**2 <= width(y)**2*y
    # A smaller, unrounded model in disjoint bands to enumerate all ordered sums.
    samples = []
    for lo,hi in ((1500,2400),(4500,7000),(18000,25000),(80000,110000)):
        leaf = [a for a in points if lo <= a <= hi]
        reps = set(parent[a] for a in leaf)
        assert len(reps)*(2+width(hi)/2) >= len(leaf)
        sums = Counter(x+y for x in reps for y in reps)
        assert len(sums)*max(sums.values()) >= len(reps)**2
        harmonic = sum(1/n for n in sums)
        assert harmonic >= len(reps)**2/(max(sums.values())*2*hi)*(1-1e-12)
        samples.append([len(leaf),len(reps),len(sums)])
    print(json.dumps(dict(exponent=exponent,initial=len(points),retained=len(kept),
                    worst_fiber=max(loads.values()),leaves=samples)))
