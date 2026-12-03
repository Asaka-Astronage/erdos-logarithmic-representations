"""Exact ordinary sum coverage with all ordered sums capped, including sums above N."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def recount(points, n):
    counts = Counter(a + b for a in points for b in points)
    return max(counts.values(), default=0), sum(s in counts for s in range(1, n + 1))


def all_caps(pool, n):
    best = [(0, ()) for _ in range(9)]
    for mask in range(1 << len(pool)):
        points = tuple(x for i, x in enumerate(pool) if mask >> i & 1)
        peak, score = recount(points, n)
        for cap in range(max(1, peak), 9):
            if score > best[cap][0]:
                best[cap] = (score, points)
    return best


def ruzsa(p):
    generator = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p-1)}) == p-1)
    return {n for n in range(p*(p-1)) if pow(generator, n, p) == n % p}


def main():
    path = Path(__file__).resolve().parents[1] / 'doubling-windows' / 'finite.py'
    spec = spec_from_file_location('previous_finite', path)
    solver = module_from_spec(spec)
    spec.loader.exec_module(solver)
    for n in (11, 27, 35):
        check = all_caps(range(n + 1), n) if n == 11 else None
        for cap in range(1, 9):
            score, peak, _, points = solver.optimum(1, n, cap)
            assert recount(points, n) == (peak, score) and peak <= cap
            if check:
                assert check[cap][0] == score
            print('free', n, cap, score, points)
    for p, n, h in [(5, 26, 7), (7, 51, 16), (7, 51, 21)]:
        m = p*(p-1)
        mother = ruzsa(p)
        residues = mother | {(d + h) % m for d in mother}
        pool = [x for x in range(n + 1) if x % m in residues]
        best = all_caps(pool, n)
        print('pool', p, n, h, pool)
        for cap in range(1, 9):
            score, points = best[cap]
            peak, actual = recount(points, n)
            assert actual == score and peak <= cap
            print('two', p, n, h, cap, score, points)


if __name__ == '__main__':
    main()
