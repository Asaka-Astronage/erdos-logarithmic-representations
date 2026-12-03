"""Integer local search in a finite window. The path and every score are reproducible."""
import random
from collections import Counter

LEFT, RIGHT = 24, 143
TRIALS, STEPS = 12, 9000

def cost(count):
    if count == 0:
        return 100
    if count > 9:
        return 100 * (count - 9)
    return int(count // 2 in (2, 3))

def recount(a):
    r = [0] * (2 * RIGHT + 1)
    for x in a:
        for y in a:
            r[x + y] += 1
    return r

def search():
    rng = random.Random(20261130)
    best = None
    for trial in range(TRIALS):
        a = {v for v in range(RIGHT + 1) if rng.randrange(7) == 0}
        r = recount(a)
        score = sum(cost(v) for v in r[LEFT:RIGHT + 1])
        for step in range(STEPS):
            x = rng.randrange(RIGHT + 1)
            inc = -1 if x in a else 1
            updates = [(x + y, 2 * inc) for y in a if y != x and LEFT <= x + y <= RIGHT]
            if LEFT <= 2 * x <= RIGHT:
                updates.append((2 * x, inc))
            delta = sum(cost(r[k] + d) - cost(r[k]) for k, d in updates)
            if delta > 0 and rng.randrange(10 + 2 * delta * delta):
                continue
            for k, d in updates:
                r[k] += d
            a.symmetric_difference_update({x})
            score += delta
            if best is None or best[0] > score:
                best = (score, sorted(a))
    return best

if __name__ == "__main__":
    score, elements = search()
    counts = recount(elements)
    levels = counts[LEFT:RIGHT + 1]
    assert score == sum(map(cost, levels)) and min(levels) >= 1 and max(levels) <= 9
    print("window", LEFT, RIGHT, "score", score, "A", elements)
    print("r", sorted(Counter(levels).items()))
    print("U", sorted(Counter(x // 2 for x in levels).items()))
