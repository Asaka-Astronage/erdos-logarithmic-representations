"""Check the signed triple formula and genuine integer joins."""
from bisect import bisect_right
from collections import Counter
from math import cos, isqrt, lcm, pi


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def prime_after(h, minimum):
    modulus = lcm(8, *(q for q in range(3, h + 1, 2) if is_prime(q)))
    k = (minimum + 1) // modulus + 1
    while not is_prime(k * modulus - 1):
        k += 1
    return k * modulus - 1


def packet(p, h):
    radix = 2*p + h + 1
    indices = sorted({i*i % p for i in range(1, p)})
    return radix, indices, [radix*i + i*i % p for i in indices]


def counts_at_targets(p, h, indices, targets):
    selected = set(indices)
    inverses = {i: pow(i, -1, p) for i in indices}
    result = []
    for f in targets:
        c = -f * pow(2, -1, p) % p
        total = 0
        for i in indices:
            j = c * inverses[i] % p
            k = i+j
            if j in selected and k in selected and i*i % p + j*j % p - k*k % p == f:
                total += 1
        result.append(total)
    return result


def direct(points, offsets):
    sums = Counter(a+b for a in points for b in points)
    return [sum(sums[s+f] for s in points) for f in offsets], max(sums.values())


def coverage(points, x):
    # Input is Sidon. Count unordered pairs with both endpoints in the packet.
    return sum(max(0, bisect_right(points, x-a) - i) for i, a in enumerate(points))


def thinned(indices, p):
    # Round cumulative desired counts. Every prefix has rounding error < 1.
    keep, target = [], 0.0
    for i in indices:
        target += cos(pi*i/(2*p))
        if int(target) > len(keep):
            keep.append(i)
    return keep


if __name__ == '__main__':
    h = 8
    old = [1, 3, 4, 8]
    offsets = list(range(1, h+1))
    for minimum in (100, 1000, 5000, 20000, 80000):
        p = prime_after(h, minimum)
        radix, indices, points = packet(p, h)
        n = radix*p
        positive = counts_at_targets(p, h, indices, offsets)
        negative = counts_at_targets(p, h, indices, [f-h-1 for f in offsets])
        assert not any(positive)
        if p <= 2000:
            assert direct(points, offsets) == (positive, 2)
            assert direct([a+h+1 for a in points], offsets) == (negative, 2)
            assert direct(old+points, [])[1] == 2
        shaped = [radix*i + i*i % p for i in thinned(indices, p)]
        print('p, size, T(S), T(S+H+1), shifted mean/p', p, len(points),
              positive, negative, f'{sum(negative)/(p*h):.6f}')
        print('coverage at N, sqrt(2)N, cosine at N',
              f'{coverage(points,n)/n:.6f}',
              f'{coverage(points,isqrt(2*n*n))/isqrt(2*n*n):.6f}',
              f'{coverage(shaped,n)/n:.6f}')
    # Two complete successive ordinary blocks, directly check the union.
    p1 = 7
    _, _, s1 = packet(p1, 1)
    f = [1] + s1
    h2 = max(f)
    # For the join only the anchors in f need to be quadratic residues.
    p2 = next(p for p in range(h2+1, 20000) if p % 8 == 7 and is_prime(p)
              and all(pow(a, (p-1)//2, p) == 1 for a in f))
    _, _, s2 = packet(p2, h2)
    assert direct(f+s2, [])[1] == 2
    hits, _ = direct(s2, f)
    assert not any(hits)
    print('consecutive stages', p1, p2, 'old', f, 'new size', len(s2),
          'global peak', 2, 'hits', hits)
