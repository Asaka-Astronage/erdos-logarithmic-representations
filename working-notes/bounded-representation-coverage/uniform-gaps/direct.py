"""Check mixed differences, the nonunique grid test, and the cap-8 example."""
from collections import Counter, defaultdict
from itertools import combinations, product


def peak(points):
    return max(Counter(a+b for a in points for b in points).values(), default=0)


def representations(left, right):
    fibers = defaultdict(list)
    for b, d in product(left, right):
        fibers[b+d].append((b, d))
    return fibers


def check_direct(left, right):
    entries = list(product(left, right))
    differences = Counter((u+v)-(s+z) for u,v in entries for s,z in entries
                          if u != s and v != z and u+v > s+z)
    assert max(differences.values(), default=0) <= 16
    # Repeat the colour-restricted injectivity test for every bipartition.
    for a in range(1 << len(left)):
        for b in range(1 << len(right)):
            pos, neg = [], []
            for i, u in enumerate(left):
                for j, v in enumerate(right):
                    colors = (a >> i & 1, b >> j & 1)
                    if colors == (1, 1):
                        pos.append(u+v)
                    if colors == (0, 0):
                        neg.append(u+v)
            diffs = [x-y for x in pos for y in neg]
            assert len(diffs) == len(set(diffs))


def check_two_collisions():
    # Two disjoint copies translated independently. The second may match a forbidden shift.
    regular = forced = 0
    for first_gap, second_gap in product(range(1, 5), repeat=2):
        if first_gap == second_gap:
            continue
        u, v = (0, first_gap), (0, first_gap)
        pairs = [(0, first_gap), (first_gap, 0)]
        forbidden = {a-b for a in u for b in v}
        for bu, dv in product(range(10, 18), repeat=2):
            p = [(bu, dv+second_gap), (bu+second_gap, dv)]
            b = {a for a, _ in p}
            d = {z for _, z in p}
            a = set(representations(set(u) | b, set(v) | d))
            star = bool({x-y for x in b for y in d} & forbidden)
            if not star:
                target = sum(pairs[0])+sum(p[0])
                assert sum(target-x in a for x in a) >= 10
                forced += 1
            else:
                regular += 1
                for mask in range(4):
                    chosen = {z for i,z in enumerate(sorted(b)) if mask >> i & 1}
                    rest = {y for y in d if all(y+f not in chosen for f in forbidden)}
                    assert len(representations(chosen, rest)) == len(chosen)*len(rest)
            for x,y in product(b,d):
                if x-y in forbidden:
                    continue
                surviving = 0
                for mask in range(4):
                    chosen = {z for i,z in enumerate(sorted(b)) if mask >> i & 1}
                    surviving += x in chosen and all(y+f not in chosen for f in forbidden)
                assert surviving * 2**(1+len(forbidden)) >= 4
    print("two-collision configurations: offset obstruction", regular,
          "ten actual ordered sums", forced)


if __name__ == "__main__":
    total = direct = 0
    for b in combinations(range(7), 3):
        for d in combinations(range(9), 2):
            sums = representations(b,d)
            if peak(sums) <= 7:
                total += 1
                if len(sums) == len(b)*len(d):
                    check_direct(b,d)
                    direct += 1
    print("cap <= 7 factor pairs", total, "direct with all colourings checked", direct)
    # A large finite extension of each possible collision must have peak >= 6.
    for gap in range(1, 16):
        left, right = [0,gap,100], [0,gap,1000]
        a = set(representations(left,right))
        assert sum(gap+1100-x in a for x in a) >= 6
    check_two_collisions()
    for mask in range(1, 256):
        e = {i for i in range(8) if mask >> i & 1}
        a = {3*x+d for x in e for d in (0,1)}
        assert peak(a) == 2*peak(e)
        assert {x+y for x in a for y in a} == {3*(x+y)+r for x in e for y in e for r in range(3)}
    print("ternary boundary checked on 255 sets")
