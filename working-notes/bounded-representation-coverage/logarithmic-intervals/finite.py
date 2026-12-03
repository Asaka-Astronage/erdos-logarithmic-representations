"""Finite prefix coverage with ordered pairs and a cap on all sums."""
from collections import Counter
from itertools import combinations


def histogram(points):
    return Counter(a + b for a in points for b in points)


def within_budget(x, cap, budget):
    """A DFS in increasing membership order. A hole at n is final after deciding n."""
    nodes = 0
    def visit(n, points, levels, holes):
        nonlocal nodes
        nodes += 1
        if n == x + 1:
            return points
        mixed = points << n
        if not points or (cap >= 2 and not (mixed & levels[cap - 1])):
            extra = [levels[d] | (mixed & levels[max(0, d - 2)]) for d in range(1, cap + 1)]
            extra[0] |= 1 << (2 * n)
            lost = n > 0 and not ((extra[0] >> n) & 1)
            if holes + lost <= budget:
                found = visit(n + 1, points | (1 << n), [-1] + extra, holes + lost)
                if found is not None:
                    return found
        lost = n > 0 and not ((levels[1] >> n) & 1)
        if holes + lost <= budget:
            return visit(n + 1, points, levels, holes + lost)
        return None
    mask = visit(0, 0, [-1] + [0] * cap, 0)
    if mask is None:
        return None, nodes
    witness = [a for a in range(x + 1) if (mask >> a) & 1]
    counts = histogram(witness)
    assert max(counts.values(), default=0) <= cap
    assert sum(not counts[n] for n in range(1, x + 1)) <= budget
    return witness, nodes


def fewest_holes(x, cap):
    nodes = 0
    for holes in range(x + 1):
        witness, used = within_budget(x, cap, holes)
        nodes += used
        if witness is not None:
            return x - holes, nodes, witness


def small_checks():
    for x in range(1, 10):
        opt = [0] * 8
        for size in range(x + 2):
            for points in combinations(range(x + 1), size):
                r = histogram(points)
                value = sum(r[n] > 0 for n in range(1, x + 1))
                for cap in range(max(1, max(r.values(), default=0)), 8):
                    opt[cap] = max(opt[cap], value)
        assert all(fewest_holes(x, c)[0] == opt[c] for c in range(1, 8))
    print("all masks, X=1..9, caps 1..7: OK")


def prefix_witnesses():
    # Ranges from GHHP and the previous round's optimal prefix witnesses.
    tests = [(0, [0]), (5, [0, 1, 3, 5]), (12, [0, 1, 2, 5, 8, 11]),
             (55, [0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53]),
             (69, [0, 1, 3, 4, 5, 6, 10, 15, 17, 23, 31, 39, 47, 55, 63])]
    for cap, (end, points) in enumerate(tests, 1):
        r = histogram(points)
        assert all(1 <= r[n] <= cap for n in range(end + 1))
        assert max(r.values()) == (1, 3, 4, 7, 7)[cap-1]
        print("prefix witness", cap, end, "global max", max(r.values()))


if __name__ == "__main__":
    small_checks()
    prefix_witnesses()
    for x in (18, 26, 34, 48, 56, 70):
        caps = range(1, 4) if x < 48 else range(4, 9)
        for cap in caps:
            score, nodes, points = fewest_holes(x, cap)
            print("opt", x, cap, score, "nodes", nodes, points, flush=True)
