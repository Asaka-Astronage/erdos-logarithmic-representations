"""Check root multiplicities with arbitrary pointwise choices of signed rational maps."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random


def peak(points):
    return max(Counter(a + b for a in points for b in points).values(), default=0)


def generate(rng, depth, base):
    sets = [set(range(base))]
    edges = []
    for i in range(depth):
        size = base << i
        menu = [(Fraction(1), size), (Fraction(-1), 2*size-1)]
        for slope in (Fraction(2), Fraction(-1, 2), Fraction(3, 2)):
            offset = Fraction(rng.randrange(2*size, 4*size), 2)
            menu.append((slope, offset))
        options = defaultdict(list)
        for tag, (m,b) in enumerate(menu,1):
            for a in sets[-1]:
                y = m*a+b
                if y.denominator == 1 and size <= y < 2*size:
                    options[int(y)].append((a, tag, m, b))
        assigned = {a: (a, 0, Fraction(1), Fraction(0)) for a in sets[-1]}
        for y, choices in options.items():
            if rng.random() < .78:
                assigned[y] = rng.choice(choices)
        edges.append(assigned)
        sets.append(set(assigned))
    return sets, edges


def check(sets, edges, sample, depth, rng):
    words = defaultdict(dict)
    bins = Counter()
    for value in sample:
        parent, slope, offset, labels = value, Fraction(1), Fraction(0), []
        for edge in reversed(edges[-depth:]):
            parent, tag, new_slope, new_offset = edge[parent]
            offset += slope*new_offset
            slope *= new_slope
            labels.append(tag)
        label = tuple(labels)
        assert slope*parent+offset == value
        word = words[label]
        assert parent not in word
        word[parent] = (value, slope, offset)
        bins[parent,abs(slope)] += 1
    assert len(words) <= 6**depth
    common = 0
    doubling = 0
    sign_reversed = 0
    for left,right in combinations(words.values(),2):
        roots = left.keys() & right.keys()
        if not roots: continue
        z = next(iter(roots))
        a,b = left[z][1],right[z][1]
        if abs(a)!=abs(b): continue
        common += len(roots)
        # Verify actual integer sums on the common subset (or a subsample on the larger test).
        small = sorted(roots)
        if len(small)>7: small=rng.sample(small,7)
        x = [left[u][0] for u in small]
        y = [right[u][0] for u in small]
        assert set(x).isdisjoint(y)
        assert peak(x+y) >= 2*peak(small)
        if a == -b:
            assert peak(x+y) >= 2*len(small)
            sign_reversed += 1
        doubling += 1
    assert common == sum(m*(m-1)//2 for m in bins.values())
    slopes={s for _,s in bins}
    assert len(slopes) <= (depth+1)**3
    count=len(sample)
    root_max=len(sets[-1-depth])
    if count >= 2*root_max*len(slopes):
        assert 4*common*root_max*len(slopes)>=count**2
    return doubling, sign_reversed


def main():
    rng=Random(147383)
    checked = equal_pairs = reflected = 0
    for base,depth,repeats in ((3,2,8),(6,3,32),(16,4,48)):
        for run in range(repeats):
            sets, edges = generate(rng,depth,base)
            seq = sorted(sets[-1])
            if run==0 and base==3:
                samples=([z for j,z in enumerate(seq) if bits >> j & 1] for bits in range(1,2**len(seq)))
            else:
                samples=(seq, [z for z in seq if rng.randrange(3)])
            for sample in samples:
                if not sample: continue
                for w in range(1,depth+1):
                    a,b=check(sets,edges,sample,w,rng)
                    equal_pairs+=a
                    reflected+=b
                    checked+=1
    print('distinct (sample,depth) checks',checked,'shared-slope pair tests',equal_pairs,
          'opposite orientation',reflected)


if __name__=='__main__':
    main()
