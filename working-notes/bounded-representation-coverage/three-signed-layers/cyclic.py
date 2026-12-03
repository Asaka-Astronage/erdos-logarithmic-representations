"""Exhaust colourings and BOTH shifts. Shifts are CRT group elements (integer residues)."""
from itertools import product
from collections import Counter


def digits(p):
    g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p-1)}) == p-1)
    return [i + (p-1)*((i-pow(g, i, p)) % p) for i in range(p-1)]


def bits(values, m):
    return sum(1 << v for v in {value % m for value in values})


def scan(p):
    d = digits(p)
    m = p*(p-1)
    full = (1 << m)-1

    def rot(a, k):
        k %= m
        return ((a << k) & full) | (a >> (m-k))

    best = m
    for mask in range(1 << len(d)):
        red = [v for i, v in enumerate(d) if mask >> i & 1]
        blue = [-v for i, v in enumerate(d) if not (mask >> i & 1)]
        rr = bits((x+y for x, y in product(red, repeat=2)), m)
        bb = bits((x+y for x, y in product(blue, repeat=2)), m)
        rb = bits((x+y for x, y in product(red, blue)), m)
        assert rb.bit_count() == len(red)*len(blue)
        neg = [rot(bb, 2*w) for w in range(m)]
        mix = [rot(rb, w) for w in range(m)] * 2
        for h in range(m):
            pos = rr | rot(rr, h) | rot(rr, 2*h)
            for w in range(m):
                cover = pos | neg[w] | mix[w] | mix[w+h]
                missing = m-cover.bit_count()
                if p <= 5:
                    points = red + [x+h for x in red] + [x+w for x in blue]
                    assert cover == bits((x+y for x,y in product(points, repeat=2)), m)
                if missing < best:
                    best = missing
                    witness = mask, h, w
    mask, h, w = witness
    x = [v for i, v in enumerate(d) if mask >> i & 1]
    y = [w-v for i, v in enumerate(d) if not (mask >> i & 1)]
    points = {z % m for z in x+[v+h for v in x]+y}
    counts = Counter((i+j) % m for i in points for j in points)
    assert len(counts)+best == m
    print('p,m,cases,min_holes,mask,h,w,cyclic_peak',
          p, m, (1 << len(d))*m*m, best, mask, h, w, max(counts.values()), flush=True)


if __name__ == '__main__':
    for prime in (3, 5, 7, 11, 13):
        scan(prime)
