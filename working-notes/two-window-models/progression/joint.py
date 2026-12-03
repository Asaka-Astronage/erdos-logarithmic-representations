"""Exact one-band projection for the three simultaneous necessary conditions."""
from itertools import combinations
from math import isqrt


def scan(L, q, m):
    x = list(range(0, m*q, q))
    assert max(x) < L/2
    high = []
    total = [0]*(4*L)
    own = [0]*(4*L)
    bound = L//4
    passed = [0]*3
    best = None
    witness = None
    grid = {q, (m-1)*q, m*q, (m+1)*q}

    def visit(y, missed):
        # At this point targets smaller than y have their final first-band counts.
        nonlocal best, witness
        if missed > bound:
            return
        if y == 2*L:
            passed[0] += 1
            if not any(v >= 3 for v in own[2*L:3*L]):
                return
            passed[1] += 1
            pairs = sum(b-a in grid for a, b in combinations(high, 2))
            if pairs < isqrt(L):
                return
            passed[2] += 1
            changes = sum((own[n]-own[n-q]) % 3 != 0 for n in range(2*L+q, 3*L))
            key = (changes, missed)
            if best is None or key < best:
                best, witness = key, tuple(high)
            return
        visit(y+1, missed+(total[y] not in (1, 4)))
        mixed = [y+a for a in x]
        yy = [y+b for b in high]
        if any(total[n] == 4 for n in mixed+yy):
            return
        for n in mixed+yy:
            total[n] += 1
        for n in yy:
            own[n] += 1
        high.append(y)
        visit(y+1, missed+(total[y] not in (1, 4)))
        high.pop()
        for n in yy:
            own[n] -= 1
        for n in mixed+yy:
            total[n] -= 1

    visit(L, 0)
    if witness is not None:
        u = [0]*(4*L)
        hh = [0]*(4*L)
        for a, b in combinations(x+list(witness), 2):
            u[a+b] += 1
            if a >= L and b >= L:
                hh[a+b] += 1
        assert max(u[L:]) <= 4 and max(hh[2*L:3*L]) >= 3
        assert sum(b-a in grid for a, b in combinations(witness, 2)) >= isqrt(L)
        assert best == (sum((hh[n]-hh[n-q]) % 3 != 0 for n in range(2*L+q, 3*L)),
                        sum(u[n] not in (1, 4) for n in range(L, 2*L)))
    print(f'L={L},q={q},m={m} passed={passed} optimum={best} Y={witness}', flush=True)


if __name__ == '__main__':
    for length, step, size in [(12,1,4), (16,2,4), (20,2,5), (24,2,6), (32,3,5)]:
        scan(length, step, size)
