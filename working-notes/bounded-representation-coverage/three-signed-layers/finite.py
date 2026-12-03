"""Exact ordinary prefix maxima. Reuse the previous round's global-cap solver."""
import ast
import importlib.util
from fractions import Fraction
from collections import Counter
from pathlib import Path

previous = Path(__file__).resolve().parents[1] / 'doubling-windows' / 'finite.py'
spec = importlib.util.spec_from_file_location('round5_finite', previous)
solver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(solver)


def brute_force(top):
    best = [0] * 9
    for mask in range(1 << (top + 1)):
        points = [x for x in range(top + 1) if mask >> x & 1]
        counts = Counter(a+b for a in points for b in points)
        peak = max(counts.values(), default=0)
        score = sum(n in counts for n in range(1, top+1))
        for cap in range(max(1, peak), 9):
            best[cap] = max(best[cap], score)
    return best


if __name__ == '__main__':
    independent = brute_force(13)
    for cap in range(1, 9):
        for top in (13, 22, 31):
            score, peak, visits, points = solver.optimum(1, top, cap)
            if top == 13:
                assert score == independent[cap]
            print(cap, top, score, peak, visits, points)

    source = previous.parents[1] / 'growth' / 'finite.txt'
    for line in source.read_text().splitlines():
        if line.startswith('prefix '):
            heading, witness = line.split('(',1)
            _, cap, end, _, _, expected_peak = heading.split()
            points = ast.literal_eval('('+witness)
            cap, end = int(cap), int(end)
            counts = Counter(a+b for a in points for b in points)
            assert all(1 <= counts[n] <= cap for n in range(end+1))
            assert max(counts.values()) == int(expected_peak)
            print('N witness',cap,end,max(counts.values()))

    # All subsets of [0,9]. Largest Sidon submask and exact one-colour deletion cost.
    size = 10
    largest = [0]*(1 << size)
    max_cost = 0
    for mask in range(1 << size):
        points = [x for x in range(size) if mask >> x & 1]
        counts = Counter(a+b for a in points for b in points)
        if max(counts.values(),default=0) <= 2:
            largest[mask] = mask
        else:
            largest[mask] = max((largest[mask ^ (1 << x)] for x in points),key=int.bit_count)
        b = mask.bit_count()-largest[mask].bit_count()
        max_cost = max(max_cost,b)
        # N=9, sqrt(N)=3. Integral of B(y)^2/y^2 as an exact fraction.
        integral = Fraction(0)
        for n in range(3,9):
            prefix = (1 << (n+1))-1
            full_count = (mask & prefix).bit_count()
            kept = (largest[mask] & prefix).bit_count()
            assert kept >= full_count-b
            integral += Fraction(kept**2,n*(n+1))
        assert integral <= 100
    print('single-colour deletion check',1 << size,'max cost',max_cost)
