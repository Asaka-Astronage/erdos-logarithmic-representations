"""Direct finite checks of digit counts, one-curve lifting, and balanced lifting."""
import json
import os


def digit_points(m, i, bit):
    points = [0]
    for j in range(m):
        if (j >> (i - 1)) & 1 == bit:
            points = [a + d * 4 ** j for a in points for d in range(4)]
    return points


def kw_blocks():
    out = []
    for h in (1, 2):
        left, right = (digit_points(4 * h, i, 1) for i in (1, 2))
        reps = {}
        for a in left:
            for b in right:
                n = a + b
                reps[n] = 1 + reps.get(n, 0)
        assert len(reps) == 112 ** h and max(reps.values()) == 4 ** h
        out.append(dict(blocks=h, count=len(reps), pair_peak=max(reps.values())))
    return dict(test='KW fixed pair, unrestricted threshold', cases=out)


def parabola(p):
    mod = 7
    curves = [(0, 1, 0), (1, 3, 1), (2, 9, 5), (4, 2, 1)]
    squares = {x * x % p for x in range(p)}
    inv8 = pow(8, -1, p)
    predicted = [set() for _ in range(mod * p)]
    for v, b, c in curves:
        for w, d, e in curves:
            for h in range(p):
                center = (h * h + d * h + c + e - (b - d - 2 * h) ** 2 * inv8) % p
                predicted[((v + w) % mod) * p + h].update((center + 2 * q) % p for q in squares)
    if p <= 61:
        points = [(v, x, (x * x + b * x + c) % p) for v, b, c in curves for x in range(p)]
        actual = [set() for _ in predicted]
        for v, x, y in points:
            for w, z, t in points:
                actual[((v + w) % mod) * p + (x + z) % p].add((y + t) % p)
        assert predicted == actual
    holes = mod * p * p - sum(map(len, predicted))
    return dict(test='equal curvature, 4 labels in Z/7', p=p, holes=holes,
                hole_fraction=holes / (mod * p * p))


def balanced_lift():
    p, start, stop = 29, 16, 600
    mod = p * p
    alpha = .20
    low = sorted({(x + p * (a * x * x + e)) % mod
                  for x in range(p) for a in (3, 4, 6) for e in (0, -1)})
    pairs = {}
    for k, a in enumerate(low):
        for l, b in enumerate(low):
            pairs.setdefault((a + b) % mod, (k, l, (a + b) // mod))
    assert len(pairs) == mod
    high = set(range(4, 29)) | set(range(180, 271))
    high_witness = {}
    for a in high:
        for b in high:
            if min(a, b) >= alpha * (a + b):
                high_witness[a + b] = a, b
    positions = set()
    stages = []
    lower = start
    while lower < stop:
        upper = min(lower * lower, stop)
        q = lower // 16
        stages.append((lower, upper, q))
        positions.update(c + mod * (a + k % q) for k, c in enumerate(low) for a in high
                         if alpha * lower / 2 <= a <= upper)
        lower *= lower
    missed_weight = 0.0
    counted = 0
    failed_bins = set()
    for lower, upper, q in stages:
        for h in range(lower, upper):
            for r, (k, l, carry) in pairs.items():
                n = mod * h + r
                y = h - carry - k % q - l % q
                assert 3 * h <= 4 * y <= 4 * h
                if y not in high_witness:
                    failed_bins.add(n.bit_length() - 1)
                    missed_weight += 1 / n
                    continue
                a, b = high_witness[y]
                x = mod * (a + k % q) + low[k]
                z = mod * (b + l % q) + low[l]
                assert x in positions and z in positions and x + z == n
                assert min(x, z) >= alpha * n / 3
                counted += 1
    bad_high = {y for y in range(1, stop + 1) if y not in high_witness}
    upper_weight = 2 * sum(1 / y for y in bad_high)
    assert missed_weight <= upper_weight
    bad_high_bins = {y.bit_length() - 1 for y in bad_high}
    assert all(any(abs(j - (mod.bit_length() - 1) - k) <= 2 for k in bad_high_bins)
               for j in failed_bins)
    return dict(test='balanced lifting across two upper bands', lo=mod * start,
                hi=mod * stop - 1, total=mod * (stop-start), certified=counted,
                uncertified_weight=missed_weight, bound=upper_weight)


if __name__ == '__main__':
    if os.getloadavg()[0] > 18:
        raise SystemExit('One-minute load exceeds 18. No verification started.')
    print(json.dumps(kw_blocks()))
    for prime in (29, 61, 251):
        print(json.dumps(parabola(prime)))
    print(json.dumps(balanced_lift()))
