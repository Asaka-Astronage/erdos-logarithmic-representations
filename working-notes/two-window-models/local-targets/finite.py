"""Enumerate first-window demand masks under a common second-window cap."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random


def submasks(mask):
    full = mask
    while True:
        yield mask
        if mask == 0:
            break
        mask = (mask - 1) & full


def analyse(L, Y):
    u = Counter(a+b for a,b in combinations(Y, 2))
    if max(u.values(), default=0) > 4:
        return
    full = (1 << L) - 1
    bad = []
    # Compact the minimal subsets which already overload an I2 row.
    for n in range(2*L, 4*L):
        neighbors = [n-y for y in Y if 0 <= n-y < L]
        for choice in combinations(neighbors, 5-u[n]):
            bad.append(sum(1 << x for x in choice))
    bans = []
    for b in sorted(set(bad), key=int.bit_count):
        if all(b & a != a for a in bans):
            bans.append(b)

    seen = set()
    for mask in range(full+1):
        if any(mask & b == b for b in bans):
            continue
        X = [x for x in range(L) if mask >> x & 1]
        sums = {x+y for x in X for y in Y if L <= x+y < 2*L}
        sums.update(a+b for a,b in combinations_with_replacement(X,2) if a+b >= L)
        coverage = sum(1 << (n-L) for n in sums)
        seen.add(coverage)
        if coverage == full:
            return 0, full, 0, 0
    maximal = []
    for c in sorted(seen, key=int.bit_count, reverse=True):
        if all(c & m != c for m in maximal):
            maximal.append(c)
    admissible = set().union(*(set(submasks(c)) for c in maximal))
    core = min((s for s in range(1,full+1) if s not in admissible),
               key=lambda s: (s.bit_count(),s))
    return core.bit_count(), max(maximal, key=int.bit_count), core, len(admissible)


def verify(L, Y, result):
    k, best, core, count = result
    feasible = set()
    examples = {}
    for mask in range(1 << L):
        P = sorted(Y | {i for i in range(L) if mask >> i & 1})
        pairs = Counter(a+b for a,b in combinations(P,2))
        if any(pairs[n]>4 for n in range(2*L,4*L)):
            continue
        c = sum(1<<(n-L) for n in range(L,2*L) if pairs[n] or (n%2==0 and n//2 in P))
        feasible.update(submasks(c))
        examples[c] = [x for x in P if x < L]
    if L == 7:
        print('maximal cover certificates (omissions, low)')
        for c in sorted(examples):
            if not any(c != d and c & d == c for d in examples):
                print([n for n in range(L,2*L) if not c >> (n-L) & 1],examples[c])
    assert len(feasible) == count and core not in feasible and best in feasible
    assert all(s in feasible for s in range(1<<L) if s.bit_count() < k)
    assert max(s.bit_count() for s in feasible) == best.bit_count()
    return [L+i for i in range(L) if core >> i & 1]


def run(L, pool):
    histogram = Counter()
    left_counts = Counter()
    left_champion = None
    champion = None
    total = 0
    for Y in pool:
        total += 1
        result = analyse(L,Y)
        if result is None:
            continue
        k = result[0]
        histogram[k] += 1
        if sum(4*y < 5*L for y in Y) >= 2:
            left_counts[k] += 1
            if k and (left_champion is None or left_champion[0][0]<k):
                left_champion = result,Y.copy()
        if k and (champion is None or champion[0][0] < k):
            champion = result,Y.copy()
    print('L',L,'examined',total,'distribution (0 = extendible)',sorted(histogram.items()))
    print('two or more points in [L,5L/4)',sorted(left_counts.items()))
    if left_champion:
        result,Y = left_champion
        print('left-filter witness',sorted(Y),'min size',result[0])
    if champion:
        result,Y = champion
        print('witness', sorted(Y),'min size',result[0],'core',verify(L,Y,result),
              'max covered',result[1].bit_count(),'feasible demand subsets',result[3])


def greedy_sample(L, samples):
    rng = Random(1000+L)
    for _ in range(samples):
        Y = set()
        u = Counter()
        order = list(range(L,3*L))
        rng.shuffle(order)
        for v in order:
            if all(u[v+y]<4 for y in Y):
                u.update(v+y for y in Y)
                Y.add(v)
        yield Y


if __name__ == '__main__':
    for L in (5,6,7):
        run(L, ({L+i for i in range(2*L) if mask >> i & 1}
                for mask in range(1 << (2*L))))
    for L in (9,11,13):
        run(L,greedy_sample(L,200))
