"""Ordinary marked differences, the four-centre test, and the analytic constants."""
import math
from collections import Counter
from fractions import Fraction
from itertools import product
from charts import table


def marked_differences():
    cases = Counter()
    for name in ('Ruzsa', 'Bose', 'Singer'):
        m, pos, _ = table(5, name)
        parent = {(a-b) % m:x for x, a in pos.items() for y, b in pos.items() if x != y}
        labels = list(pos)
        for shift in (1, m//2, m-1):
            # One parent point is either absent, on the first chart at its minimum
            # representative, or on the second chart, possibly at a second height.
            for assignment in product(range(3), repeat=len(labels)):
                used = []
                for x, label in zip(labels, assignment):
                    if label:
                        a = (pos[x]+(label-1)*shift) % m
                        used.append((a + m*int(label == 2 and x % 2 == 1), x, label))
                if len({a for a, _, _ in used}) != len(used):
                    continue
                diffs = {a-b for a, _, _ in used for b, _, _ in used if a > b}
                if len(diffs) != len(used)*(len(used)-1)//2:
                    continue
                for width in (max(1, m//5), m//2):
                    for label in (1, 2):
                        marks = {x for a, x, i in used if i == label and 3*a < 4*m}
                        candidates = {d for d in range(1,width+1) if parent.get(d) in marks}
                        same, cross = set(), set()
                        for a, x, i in used:
                            for b, _, j in used:
                                d = a-b
                                if d not in candidates:
                                    continue
                                if i == j:
                                    assert x in marks and i == label
                                    same.add(d)
                                else:
                                    cross.add(d)
                        assert not (same & cross) and (same | cross) == (diffs & candidates)
                        cases[name] += 1
    print('marked capacity identities', dict(cases))


def rotate(mask, shift, m):
    return ((mask << shift) | (mask >> (m-shift))) & ((1 << m)-1)


def four_centres(p):
    m, pos, _ = table(p, 'Ruzsa')
    n = len(pos)
    for centres in ((0, 1, 3, 4), (0, 2, 6, 8)):
        best = m
        for mask in range(1 << n):
            red = [pos[i+1] for i in range(n) if mask >> i & 1]
            blue = [pos[i+1] for i in range(n) if not mask >> i & 1]
            edges = {(a-b) % m for a in red for b in blue}
            assert len(edges) == len(red)*len(blue)
            hits = 0
            bits = sum(1 << e for e in edges)
            for q in centres:
                hits |= rotate(bits, q, m)
            best = min(best, m-hits.bit_count())
        print('four mixed shifts', p, centres, 'min holes', best, '/', m)


def exhaustive_marks(p, kind):
    # Max over all three independent 0/1 weights in (2), not just a common colouring.
    m, pos, _ = table(p, kind)
    digits = list(pos.values())
    n = len(digits)
    ends = {(a-b) % m:i for i,a in enumerate(digits) for b in digits if a != b}
    masks = [tuple(i for i in range(n) if mask >> i & 1) for mask in range(1 << n)]
    raw, centred = 0, 0
    for q in range(1, m):
        by_pair = [[ends.get((q+a-b) % m, n) for b in digits] for a in digits]
        for left in masks:
            for right in masks:
                c = [0]*(n+1)
                for i in left:
                    for j in right:
                        c[by_pair[i][j]] += 1
                pairs = len(left)*len(right)
                for subtract, which in ((pairs, 0), (pairs-c[n], 1)):
                    signed = [n*v-subtract for v in c[:n]]
                    value = max(sum(v for v in signed if v>0), -sum(v for v in signed if v<0))
                    if which:
                        centred = max(centred, value)
                    else:
                        raw = max(raw, value)
    print('max mark discrepancy', kind, p, 'raw', Fraction(raw,n**3),
          'centred on defined differences', Fraction(centred,n**3))


def analytic():
    # Exhaust the local rounding inequality on a rational grid.
    cases = 0
    for length in range(1, 5):
        for vals in product(range(9), repeat=length):
            v = sum(vals)
            left = min((v-8*j)**2 for j in range(length+1))
            right = length*sum(a*(8-a) for a in vals)
            assert left <= right
            cases += 1
    print('rounding checks', cases)
    for k in (1, 2, 3, 8):
        d = 1/(3*math.pi*(k+1)**2*(math.sqrt(k)+math.sqrt(2.5))**2)
        print('K, relative gap, upper density', k, f'{d:.10f}', f'{(1-d)/math.pi:.10f}')
    # Sharp elementary nearest-centre cost for constant density on [0,1].
    for cells in range(1, 10):
        cost = sum(Fraction(1, 12*cells**3) for _ in range(cells))
        assert cost == Fraction(1, 12*cells*cells)


if __name__ == '__main__':
    marked_differences()
    for prime in (7, 11, 13, 17):
        four_centres(prime)
    for name in ('Ruzsa', 'Bose', 'Singer'):
        exhaustive_marks(5,name)
    analytic()
