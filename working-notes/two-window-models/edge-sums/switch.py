"""Moment, endpoint-swap and localization checks, all sums over the integers."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
from math import comb
from check import coarse_basis, pair_counts


def moments(raw):
    mean = raw[1]
    central = [sum(comb(k, i)*(-mean)**(k-i)*raw[i] for i in range(k+1))
               for k in (2, 4)]
    v, fourth = central
    return v, fourth, fourth - 2*v*v


def empirical(values):
    values = list(values)
    return [F(sum(x**k for x in values), len(values)) for k in range(5)]


def profile():
    raw = [F(2**(2*k+1)-1, 2*k+1) for k in range(5)]
    var, m4, gap = moments(raw)
    assert (var, m4, gap) == (F(34,45), F(142,135), -F(182,2025))
    print('profile', raw[1], var, m4, m4/var**2, gap)
    ntests = 0
    for mask in range(1, 1 << 9):
        points = [i for i in range(9) if mask >> i & 1]
        v, fourth, _ = moments(empirical(points))
        _, _, summed = moments(empirical(a+b for a in points for b in points))
        assert summed == 2*(fourth-v*v) >= 0
        ntests += 1
    print('iid moment identities', ntests)


def swap_check():
    base = (0, 1, 4, 11, 26)
    all_edges = tuple(combinations(base, 2))
    tests = 0
    tight = 0
    for mask in range(1, 1 << len(all_edges)):
        edges = {e for i,e in enumerate(all_edges) if mask >> i & 1}
        oriented = edges | {(b,a) for a,b in edges}
        after, independent, true = Counter(), Counter(), Counter()
        bad = 0
        for a,b in oriented:
            for c,d in oriented:
                independent[a+d] += 1
                true[a+b] += 1
                if (a,d) in oriented and (c,b) in oriented:
                    after[a+d] += 1
                else:
                    bad += 1
                    after[a+b] += 1
        assert after == true
        tv_count = sum((true-independent).values())
        assert tv_count <= bad
        tight += tv_count == bad
        tests += 1
    print('swaps: graphs, equality', tests, tight)


def cut_example(p):
    # Large numerical modulus only for the proof of a strict fourth moment sign.
    length = 4096*(4*p)**4
    split = (p+1)//2
    b = [x + (3*length//2 if i >= split else 0)
         for i,x in enumerate(coarse_basis(p))]
    labels = sorted({length+a+c for a,c in combinations(b,2) if a+c < 3*length})
    u = pair_counts(labels)
    inside = Counter(v for n,v in u.items() if 2*length <= n < 4*length)
    outside = Counter(v for n,v in u.items() if n >= 4*length)
    assert max(u.values()) == 3 and inside[2] == 0
    light, heavy = split, p-split
    assert inside[3] == comb(light,4) + heavy*comb(light,3)
    assert outside[2] == comb(light,2)*comb(heavy,2)
    assert inside[1] == light*comb(light-1,2) + heavy*light*(light-1)
    var, fourth, sign = moments(empirical(F(y,length) for y in labels))
    gap = min(y-x for x,y in zip(labels,labels[1:]))
    print('cut', p, len(labels), inside[1], inside[3], outside[1], outside[2],
          gap, f'{float(fourth/var**2):.7f}', f'{float(sign):.7f}')
    return sign


def grid_roots():
    # Decimal cross-check only; nonnegativity for all indices is proved in the notes.
    with localcontext() as ctx:
        ctx.prec = 70
        for invh in (8, 32, 128):
            a = [1/(1+Decimal(i)/invh).sqrt() for i in range(3*invh+1)]
            root = [Decimal(1)]
            for n in range(1, len(a)):
                root.append((a[n]-sum(root[j]*root[n-j] for j in range(1,n)))/2)
            residual = max(abs(a[n]-sum(root[j]*root[n-j] for j in range(n+1)))
                           for n in range(len(a)))
            assert min(root) > 0 and residual < Decimal('1e-65')
            # Reapply the *same* convolution after the upper cutoff at t=3:
            # for four nonnegative indices of sum <2 every subpair passes.
            print('grid', invh, len(root), f'{min(root):.7g}', f'{residual:.2E}')


if __name__ == '__main__':
    profile()
    swap_check()
    for prime in (11, 19, 31, 43):
        assert cut_example(prime) < 0
    grid_roots()
