"""h 和の有限模型。標準ライブラリのみ。全ての表現は順序付き、重複可。"""
from collections import Counter
from itertools import combinations_with_replacement, product, groupby
from math import factorial, comb, isqrt
from random import Random


def pack(v, base):
    result = 0
    for value in reversed(v):
        result = result * base + value
    return result


def digits(value, base, length):
    result = []
    for _ in range(length):
        value, digit = divmod(value, base)
        result.append(digit)
    return tuple(result)


def row(p, h, weights):
    return {tuple(w * pow(t, j, p) % p for j in range(1, h + 1))
            for w in weights for t in range(p)}


def row_counts(points, p, h):
    """各多重集合を一度列挙し、その順列数を加える。"""
    wide = h * (p - 1) + 1
    encoded = sorted(pack(v, wide) for v in points)
    table = [0] * p**h
    for values in combinations_with_replacement(encoded, h):
        count = factorial(h)
        for _, run in groupby(values):
            count //= factorial(sum(1 for _ in run))
        v = tuple(x % p for x in digits(sum(values), wide, h))
        table[pack(v, p)] += count
    assert sum(table) == len(points)**h
    return table


def translate(x, y, p):
    return tuple((a + b) % p for a, b in zip(x, y))


def tree(p, gamma, d, seed):
    rng = Random(seed)
    parents = [()]
    dim = len(next(iter(gamma)))
    for _ in range(d):
        children = []
        for parent in sorted(parents):
            shift = tuple(rng.randrange(p) for _ in range(dim))
            children.extend(parent + translate(x, shift, p) for x in sorted(gamma))
        parents = children
    return set(parents)


def linear_chart(points, p, rng):
    """一様行列を生成し、可逆なものだけを採用。逆行列と同じ一様分布。"""
    dim = len(next(iter(points)))
    while True:
        rows = [[rng.randrange(p) for _ in range(dim)] for _ in range(dim)]
        echelon = [r.copy() for r in rows]
        for i in range(dim):
            pivot = next((j for j in range(i, dim) if echelon[j][i]), None)
            if pivot is None:
                break
            echelon[i], echelon[pivot] = echelon[pivot], echelon[i]
            inv = pow(echelon[i][i], -1, p)
            for j in range(i+1, dim):
                f = echelon[j][i] * inv % p
                echelon[j] = [(x-f*y) % p for x, y in zip(echelon[j], echelon[i])]
        else:
            return {tuple(sum(a*b for a,b in zip(r,v)) % p for r in rows) for v in points}


def max_plane(points, p):
    """法線の最初の非零成分を 1 に正規化。全アフィン平面を調べる。"""
    largest = 0
    for first in range(3):
        for end in product(range(p), repeat=2-first):
            normal = (0,)*first + (1,) + end
            values = Counter(sum(a*b for a,b in zip(normal,v)) % p for v in points)
            largest = max(largest, max(values.values()))
    return largest


def group_convolution(sets, p, dim):
    """有限群の正確な反復畳み込み。桁位置を分離し、各加算で剰余を取る。"""
    # 二数の和の表を左右半分ずつで保持する。
    widths = (dim // 2, dim - dim // 2)
    tables = []
    for width in widths:
        vectors = [digits(i, p, width) for i in range(p**width)]
        tables.append([[pack(translate(x, y, p), p) for y in vectors] for x in vectors])
    cut = p**widths[0]
    distribution = {0: 1}
    for points in sets:
        out = Counter()
        for point in points:
            high, low = divmod(pack(point, p), cut)
            low_row, high_row = tables[0][low], tables[1][high]
            for idx, mult in distribution.items():
                a, b = divmod(idx, cut)
                out[cut * high_row[a] + low_row[b]] += mult
        distribution = out
    assert sum(distribution.values()) == prod_sizes(sets)
    return distribution


def prod_sizes(sets):
    size = 1
    for points in sets:
        size *= len(points)
    return size


def integer_stage(p, h, points, height):
    dim = len(next(iter(points)))
    mod = p**dim
    corrections = {p * pack(v, p) for v in product(range(h), repeat=dim - 1)}
    labels = {(pack(x, p) - c) % mod for x in points for c in corrections}
    return {(1 + j) * mod + c for j in range(height + 1) for c in labels}


def integer_counts(sets):
    """桁あふれのない整数多項式積。係数抽出はビット境界で正確に行う。"""
    width = (prod_sizes(sets).bit_length() + 7) // 8
    polynomial = 1
    for points in sets:
        blocks = bytearray((max(points) + 1) * width)
        for x in points:
            blocks[width * x] = 1
        polynomial *= int.from_bytes(blocks, 'little')
    size = sum(map(max, sets)) + 1
    blocks = polynomial.to_bytes(size * width, 'little')
    result = [int.from_bytes(blocks[i:i + width], 'little')
              for i in range(0, len(blocks), width)]
    assert sum(result) == prod_sizes(sets)
    return result


def main():
    for h, primes in ((3, (7, 11, 13, 17, 19, 23, 31)),
                      (4, (7, 11, 13, 17))):
        for p in primes:
            for weights in ((1,), (1, 2, 3)):
                points = row(p, h, weights)
                counts = row_counts(points, p, h)
                holes = counts.count(0)
                first = digits(counts.index(0), p, h) if holes else None
                if len(weights) == 1:
                    assert p**h - holes == comb(p + h - 1, h)
                    assert max(counts) == factorial(h)
                if p > h * max(weights):
                    assert max(counts) <= factorial(h) * len(weights)**h
                plane = max_plane(points, p) if h == 3 else None
                if plane is not None:
                    assert plane <= h * len(weights)
                print('row', h, p, weights, len(points), holes, max(counts), first, plane)
    # 最初の二冪和がともに零になる非零射影解を、スカラー倍ごとに一度検査。
    p = 839
    assert p % 840 == 839 and all(p % k for k in range(2, isqrt(p)+1))
    isotropic = 0
    for a, b, c in product((1,2,3), repeat=3):
        for x, y in [(1,t) for t in range(p)] + [(0,1)]:
            z = (-(a*x+b*y) * pow(c,-1,p)) % p
            isotropic += (a*x*x+b*y*y+c*z*z) % p == 0
    assert isotropic == 0
    print('isotropic', p, 27*(p+1), isotropic)
    p, h, d = 5, 3, 2
    gamma = row(p, h, (1, 2, 3))
    local = row_counts(gamma, p, h)
    assert min(local) > 0
    # 旧点は別表から取った固定標本。全順序組を畳み込みで検査する。
    old = set(Random(20261129).sample(sorted(tree(p, gamma, d, 51)), p**d))
    for seed in (31, 37, 41):
        new = linear_chart(tree(p, gamma, d, seed), p, Random(seed+100))
        results = []
        for a in (0, 1, 2):
            counts = group_convolution([old] * a + [new] * (h-a), p, h*d)
            results.append((p**(h*d) - len(counts), max(counts.values())))
        assert results[0][0] == 0 and results[0][1] <= max(local)**d
        print('tree', seed, len(old), len(new), results)
    h, height = 3, 2
    past, current = (integer_stage(p, h, row(p, h, (1, 2, 3)), height)
                     for p in (7, 11))
    for points, p in ((past, 7), (current, 11)):
        counts = integer_counts([points] * h)
        lo = (2*h-1) * p**h
        hi = (h*(height+1)+1) * p**h
        assert all(counts[lo:hi]) and hi <= len(counts)
        print('integer', p, len(points), lo, hi-1, min(counts[lo:hi]), max(counts))
    for a in (1, 2):
        counts = integer_counts([past]*a + [current]*(3-a))
        print('integer_mixed', a, max(counts), counts.index(max(counts)))
    earlier = integer_stage(5, h, row(5, h, (1,2,3)), height)
    for title, sets in [('old5_old7_new11', [earlier, past, current]),
                        ('old_union_twice_new11', [past | earlier, past | earlier, current])]:
        counts = integer_counts(sets)
        print(title, list(map(len, sets)), max(counts), counts.index(max(counts)))
    p, h = 7, 4
    old = set(Random(73).sample(sorted(row(p, h, (1,2,3))), p))
    new = linear_chart(row(p, h, (1,2,3)), p, Random(79))
    shifted = new | {translate(x,(1,0,0,0),p) for x in new}
    for label, block in (('group4',new), ('group4_widened',shifted)):
        for a in range(4):
            counts = group_convolution([old]*a + [block]*(h-a), p, h)
            if label == 'group4_widened' and not a:
                assert len(counts) == p**h
            print(label, a, len(old), len(block), p**h-len(counts), max(counts.values()))
    # 対称な旧点を持つ場合、和集合だけを見ると多重度を失う。
    for m in (3, 5, 9):
        past = set(range(1, m+1))
        new = {3*m}
        counts = integer_counts([past, past, new])
        assert counts[4*m+1] == m
        print('old_weight', m, 4*m+1, counts[4*m+1])


if __name__ == '__main__':
    main()
