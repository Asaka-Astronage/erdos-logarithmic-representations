"""Enumerate both halves, checking all sums, including below the first window."""
from collections import Counter
from itertools import combinations


def run(length):
    totals = Counter()
    witness = None
    for mask in range(1 << length):
        y = [length+i for i in range(length) if mask >> i & 1]
        self_high = Counter(a+b for a,b in combinations(y,2))
        if max(self_high.values(), default=0) != 4:
            continue
        totals['high_with_four'] += 1
        hot = {n for n,k in self_high.items() if k == 4}
        candidates = [x for x in range(length) if all(x+v not in hot for v in y)]
        all_allowed = candidates+y
        possible = {a+b for a,b in combinations(all_allowed,2)}
        if not all(n in possible for n in range(length,2*length)):
            continue
        totals['full_first_protecting_four'] += 1
        ok = False
        clean = False
        best_clean = length+1

        def visit(i, low, u):
            nonlocal ok, clean, witness, best_clean
            if i == len(candidates):
                first = [u.get(n,0) for n in range(length,2*length)]
                if min(first) == 0:
                    return
                ok = True
                totals['complete_pairs'] += 1
                errors = sum(k not in (1,4) for k in first)
                best_clean = min(best_clean,errors)
                clean |= errors == 0
                if witness is None or errors < witness[0]:
                    witness = errors, low, y, sorted(hot), first
                return
            visit(i+1,low,u)
            x = candidates[i]
            added = [x+a for a in low+y]
            if any(u[n] >= 4 for n in added):
                return
            for n in added:
                u[n] += 1
            visit(i+1,low+[x],u)
            for n in added:
                u[n] -= 1

        visit(0,[],self_high.copy())
        totals['global_cap_and_cover'] += ok
        totals['global_cap_and_clean'] += clean
    print('L',length,dict(totals),'best',witness)
    if witness:
        _, x, y, hot, first = witness
        u = Counter(a+b for a,b in combinations(x+y,2))
        assert max(u.values()) == 4 and all(u[n] == 4 for n in hot)
        assert first == [u[n] for n in range(length,2*length)]


if __name__ == '__main__':
    for length in (8,9,10,11,12):
        run(length)
