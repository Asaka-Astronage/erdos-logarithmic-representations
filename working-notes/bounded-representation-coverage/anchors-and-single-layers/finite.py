"""Exact coverage in ordinary integers; the ordered cap is imposed at all sums."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


def load_solver():
    path = Path(__file__).resolve().parents[1] / 'doubling-windows' / 'finite.py'
    spec = spec_from_file_location('round5_solver', path)
    solver = module_from_spec(spec)
    spec.loader.exec_module(solver)
    return solver.optimum


def exhaustive(top, prefix=None):
    best = [0] * 9
    for mask in range(1 << (top + 1)):
        if prefix is not None and (mask & 31) != prefix:
            continue
        points = [n for n in range(top + 1) if mask & (1 << n)]
        sums = Counter(a + b for a in points for b in points)
        score = sum(n in sums for n in range(1, top + 1))
        for cap in range(max(1, max(sums.values(), default=0)), 9):
            best[cap] = max(best[cap], score)
    return best


if __name__ == '__main__':
    optimum = load_solver()
    for seed, start in [((), 0), ((1, 3, 4), 5)]:
        exact = exhaustive(14, sum(1 << x for x in seed) if start else None)
        for cap in range(1, 9):
            for top in (14, 25, 33):
                result = optimum(1, top, cap, seed, start)
                if result is None:
                    assert max(Counter(a+b for a in seed for b in seed).values()) > cap
                    print(seed, cap, top, 'infeasible')
                    continue
                score, peak, nodes, points = result
                if top == 14:
                    assert exact[cap] == score
                counts = Counter(a+b for a in points for b in points)
                assert peak == max(counts.values()) <= cap
                assert score == sum(n in counts for n in range(1, top+1))
                assert tuple(x for x in points if x < start) == seed
                print(seed, cap, top, score, peak, nodes, points)
