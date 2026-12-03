"""Exact small tests for the coverage-weighted deletion program in TARGET_COST.md."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import isqrt


def packing(points, columns, capacities):
    # Columns are (vertex set, profit). The tableau also returns the covering prices.
    columns = sorted(columns.items(), key=lambda item: tuple(sorted(item[0])))
    n, k = len(points), len(columns)
    table = [[F(a in vertices) for vertices, _ in columns] +
             [F(i == j) for j in range(n)] + [capacities[a]]
             for i, a in enumerate(points)]
    table.append([-F(reward) for _, reward in columns] + [F(0)] * (n+1))
    basis = list(range(k, k+n))
    while True:
        col = next((j for j, z in enumerate(table[-1][:-1]) if z < 0), None)
        if col is None:
            break
        _, _, row = min((table[i][-1]/table[i][col], basis[i], i)
                        for i in range(n) if table[i][col] > 0)
        table[row] = [z/table[row][col] for z in table[row]]
        for i in range(n+1):
            if i != row and table[i][col]:
                q = table[i][col]
                table[i] = [a-q*b for a, b in zip(table[i], table[row])]
        basis[row] = col
    x = dict(zip(points, table[-1][k:k+n]))
    flow = [F(0)] * k
    for i, b in enumerate(basis):
        if b < k:
            flow[b] = table[i][-1]
    assert all(sum(x[a] for a in S) >= reward for S, reward in columns)
    assert all(sum(v for (S, _), v in zip(columns, flow) if a in S) <= capacities[a]
               for a in points)
    cost = sum(capacities[a]*x[a] for a in points)
    assert cost == sum(v*reward for (_, reward), v in zip(columns, flow))
    return x, cost


def verify(points, targets, target_cap, window_cap):
    pairs = {n: [] for n in range(min(targets), max(targets)+1)}
    for a, b in combinations_with_replacement(points, 2):
        if a+b in pairs and a*a > a+b:
            pairs[a+b].append(frozenset((a, b)))
    windows = [tuple(frozenset((a,)) for a in points if x <= a <= x+isqrt(x))
               for x in range(1, 1+max(points))]
    rows = [(p, target_cap) for p in pairs.values()] + [(w, window_cap) for w in windows]
    columns = {}
    for pieces, cap in rows:
        assert sum(map(len, pieces)) == len(set().union(*pieces))
        for h in range(cap+1, len(pieces)+1):
            for subset in combinations(pieces, h):
                vertices = frozenset().union(*subset)
                columns[vertices] = max(columns.get(vertices, 0), h-cap)
    weight = {n: F(1, n) for n in targets}
    def lost(kept):
        return sum((weight[n] for n in targets if not any(p <= kept for p in pairs[n])), F(0))
    optimal = [sum(weight.values())]*2
    for mask in range(1 << len(points)):
        kept = {a for i, a in enumerate(points) if mask >> i & 1}
        peaks = [max(sum(p <= kept for p in row) for row in pairs.values()),
                 max(sum(p <= kept for p in w) for w in windows)]
        for i, (t, d) in enumerate(((target_cap, window_cap),
                                     (2*target_cap, 4*window_cap//3))):
            if peaks[0] <= t and peaks[1] <= d:
                optimal[i] = min(optimal[i], lost(kept))
    feasible_assignment = 0
    value = None
    integrality = False
    # Paying for an unassigned target is allowed even if its raw fiber is nonempty.
    for assignment in product(*(pairs[n]+[None] for n in targets)):
        m = {a: F(0) for a in points}
        holes = F(0)
        for n, p in zip(targets, assignment):
            if p is None:
                holes += weight[n]
            else:
                for a in p:
                    m[a] += weight[n]
        if value is not None and holes >= value:
            continue
        x, delta = packing(points, columns, m)
        integrality |= any(val.denominator > 1 for val in x.values())
        kept = {a for a in points if x[a] < F(1,4)}
        assert all(sum(max(0, 1-sum(x[a] for a in p)) for p in row) <= cap
                   for row, cap in rows)
        assert all(sum(p <= kept for p in row) <= 2*cap for row, cap in rows)
        assert all(3*sum(p <= kept for p in w) <= 4*window_cap for w in windows)
        assert lost(kept) <= holes+4*delta
        value = holes+delta if value is None else min(value, holes+delta)
        feasible_assignment += 1
    assert optimal[1] <= 4*value and value <= optimal[0]
    assert (value == 0) == (optimal[0] == 0)
    return len(columns), feasible_assignment, str(value), [str(v) for v in optimal], integrality


if __name__ == "__main__":
    for points, targets, cap, win in (
        ((3,4,5,6,7,8), (8,9,10,11), 1, 2),
        ((4,5,6,7,8,9), (10,12,13,14), 1, 2),
        ((4,5,6,7,8,9), (10,12,13,14), 2, 3),
        ((3,4,6,7,9,10,12), (11,13,15,16), 1, 3),
        ((3,5,6,8,9,11,12), (12,14,17,18), 1, 2),
        ((4,5,7,8,9,11,12), (12,13,16,19), 1, 3),
        ((4,8,9,10,11,12,13), (14,17,21,25,26), 1, 3),
    ):
        print(points, targets, cap, win, verify(points, targets, cap, win))
