"""Compare single-point and two-point capacity tests for each first-window target."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random


def analyse(length, high):
    u = Counter(a+b for a,b in combinations(high,2))
    four = {n for n in range(2*length,4*length) if u[n]==4}
    three = {n for n in range(2*length,4*length) if u[n]==3}
    available = [a for a in range(length) if all(a+y not in four for y in high)]
    allowed = sorted(set(available) | set(high))
    pre = set()
    post = set()
    removed = Counter()
    for a,b in combinations_with_replacement(allowed,2):
        s = a+b
        if not length <= s < 2*length:
            continue
        pre.add(s)
        collision = False
        if a < b < length:
            collision = any(n-a in high and n-b in high for n in three)
        added = {x for x in (a,b) if x < length}
        delta = Counter(x+y for x in added for y in high if 2*length <= x+y < 4*length)
        assert collision == any(u[n]+k>4 for n,k in delta.items())
        if collision:
            removed[s] += 1
        else:
            post.add(s)
    for s, k in removed.items():
        assert k <= sum(u[2*n-s] for n in three)
    joint = None
    if len(post) == length:
        # Enumerate the low subsets left after singleton bans. Check I2 only.
        covers = []
        for mask in range(1 << len(available)):
            low = [a for i,a in enumerate(available) if mask >> i & 1]
            mixed = Counter(a+y for a in low for y in high if 2*length <= a+y < 4*length)
            if any(u[n]+k > 4 for n,k in mixed.items()):
                continue
            pts = low + list(high)
            covers.append({a+b for a,b in combinations_with_replacement(pts,2)
                           if length <= a+b < 2*length})
        assert set.union(*covers) == post
        if all(len(c) < length for c in covers):
            incompatible = next(((a,b) for a,b in combinations(sorted(post),2)
                                 if all(not {a,b} <= c for c in covers)),None)
            joint = max(map(len,covers)),incompatible
    return sorted(pre-post), sum(removed.values()), sorted(four), sorted(three), joint


if __name__ == '__main__':
    length = 9
    rng = Random(20261203)
    counts = Counter()
    best = None
    joint_example = None
    for _ in range(2500):
        high = set()
        u = Counter()
        order = list(range(length,3*length))
        rng.shuffle(order)
        for v in order:
            if all(u[v+y]<4 for y in high):
                u.update(v+y for y in high)
                high.add(v)
        missing, killed, four, three, joint = analyse(length,high)
        if joint is not None:
            counts['pointwise_full_joint_fails'] += 1
            counts['incompatible_pair_exists'] += joint[1] is not None
            if joint_example is None or joint[1] is not None:
                joint_example = sorted(high),joint
        counts['samples'] += 1
        counts['extra_impossible_targets'] += len(missing)
        counts['with_extra'] += bool(missing)
        counts['candidate_pairs_removed'] += killed
        if missing and (best is None or len(missing)>len(best[1])):
            best = sorted(high),missing,four,three
    print(dict(counts))
    print('witness',best)
    print('joint witness',joint_example)
    for length, high, s, t in (
        (9,{9,10,12,13,14,15,16,17,19,22,24,25,26},9,11),
        (7,{8,9,10,11,12,13,14,17,19,20},7,8),
    ):
        u = Counter(a+b for a,b in combinations(high,2))
        def options(target):
            result = []
            for a in range(target//2 + 1):
                b = target-a
                if any(v >= length and v not in high for v in (a,b)):
                    continue
                lows = {a,b} - high
                if not violations(lows):
                    result.append((a,b,lows))
            return result
        def violations(lows):
            return [n for n in range(2*length,4*length)
                    if u[n]+sum(n-a in high for a in lows)>4]
        left, right = options(s), options(t)
        assert left and right
        for a,b,e in left:
            for c,d,f in right:
                where = violations(e|f)
                assert where
                print('two targets', (s,t), 'base_max',max(u.values()),
                      'pairs', (a,b),(c,d),'over_cap',where)
