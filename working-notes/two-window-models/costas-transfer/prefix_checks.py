"""Check the prefix charging and the short-difference count with movable exceptions."""
from bisect import bisect_right
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt
from integer_model import BinaryField


def check(points,n,bound):
    counts = Counter(b-a for a,b in combinations(points,2))
    exceptional = {h for h,m in counts.items() if m>bound}
    selected = []
    for v in points:
        if all(v-a not in exceptional for a in selected):
            selected.append(v)
    assert all(bisect_right(points,x) <= (len(exceptional)+1)*bisect_right(selected,x)
               for x in range(n+1))
    short = max(1,isqrt(n))
    # Disjoint dyadic shells, including the singleton zero. Split each into bins.
    bins = Counter()
    for v in selected:
        if v:
            start = 1 << (v.bit_length()-1)
            bins[start,(v-start)//short] += 1
        else:
            bins[0,0] += 1
    same_bin = sum(k*(k-1)//2 for k in bins.values())
    assert same_bin <= sum(b-a<=short for a,b in combinations(selected,2)) <= bound*short
    return len(exceptional),len(selected),same_bin


def two_colors():
    tested = 0
    n = 7
    for colors in product(range(3),repeat=n+1):
        parts = [[i for i,c in enumerate(colors) if c==j] for j in (1,2)]
        charges = [check(part,n,1) for part in parts]
        assert sum(row[2] for row in charges)<=2*isqrt(n)
        tested += 1
    print(f'two_colors_max_endpoint={n} assignments_under_test={tested}')


def trace_envelope(points,q):
    f = BinaryField(2*(q.bit_length()-1))
    traces = [a ^ f.powers[(i*q)%f.m] for i,a in enumerate(f.powers)]
    best = [0,0]
    for e in range(1,f.m):
        if gcd(e,f.m) != 1:
            continue
        for a in range(f.m):
            levels = Counter(traces[(a+e*p)%f.m] for p in points)
            levels.pop(0,None)
            top = sorted(levels.values(),reverse=True)
            for j in (0,1):
                best[j] = max(best[j],sum(top[:j+1]))
    return tuple(best)


if __name__ == '__main__':
    for n in (7,11):
        for b in (1,2):
            nonempty_exception = 0
            for mask in range(1<<(n+1)):
                points = [i for i in range(n+1) if mask>>i & 1]
                nonempty_exception += check(points,n,b)[0]>0
            print(f'n={n} B={b} subsets={1<<(n+1)} with_exception={nonempty_exception}')
    two_colors()
    examples = [[0],[0,1,3,5],[0,1,2,5,8,11],
                [0,1,2,4,5,7,11,16,19,24,32,40,45,53],
                [0,1,3,4,5,6,10,15,17,23,31,39,47,55,63]]
    for cap,(n,points) in enumerate(zip((0,5,12,55,69),examples),1):
        reps = Counter(a+b for a in points for b in points)
        assert all(1<=reps[s]<=cap for s in range(n+1))
        print(f'prefix={n} cap={cap} B=2 exceptions,selected,within_bins={check(points,n,2)}')
        if n>=5:
            q = 4 if n<=12 else 8
            print(f'prefix={n} points={len(points)} q={q} maximum_in_1_or_2_levels={trace_envelope(points,q)}')
