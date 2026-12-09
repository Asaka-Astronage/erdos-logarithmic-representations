import itertools

pts = range(6)
duads = [frozenset(d) for d in itertools.combinations(pts, 2)]
synthemes = []
for a in itertools.combinations(duads, 3):
    if len(set().union(*a)) == 6:
        synthemes.append(frozenset(a))
assert len(synthemes) == 15
totals = []
for T in itertools.combinations(synthemes, 5):
    if len(set().union(*T)) == 15:
        totals.append(frozenset(T))
assert len(totals) == 6, len(totals)


def act(g, T):
    return frozenset(frozenset(frozenset(g[x] for x in d) for d in s) for s in T)


from collections import Counter

bad = 0
cover = Counter()
for g in itertools.permutations(pts):
    std = any(g[i] == i for i in pts)
    ex = any(act(g, T) == T for T in totals)
    # cycle type
    seen = set()
    ct = []
    for i in pts:
        if i in seen:
            continue
        j = i
        l = 0
        while j not in seen:
            seen.add(j)
            j = g[j]
            l += 1
        ct.append(l)
    ct = tuple(sorted(ct, reverse=True))
    cover[(ct, std, ex)] += 1
    if not (std or ex):
        bad += 1
for k, v in sorted(cover.items()):
    print(k, v)
print("elements of S6 with no fixed point in either action:", bad)
# S3: 3-set U sign(2-set): element fixes a point in 2-set action iff even
bad3 = 0
for g in itertools.permutations(range(3)):
    inv = sum(1 for i in range(3) for j in range(i + 1, 3) if g[i] > g[j])
    if not (any(g[i] == i for i in range(3)) or inv % 2 == 0):
        bad3 += 1
print("S3 elements deranged in both 3-set and sign 2-set:", bad3)
# derangement fraction S6 standard
print(
    "S6 derangement fraction:", sum(v for (ct, s, e), v in cover.items() if not s) / 720
)
