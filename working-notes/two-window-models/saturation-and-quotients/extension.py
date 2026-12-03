"""Attach the exact prefix to a large stage. Check all old/new sums in order."""
from model import make_stage, digit_counts
from prefix import sample, inspect


if __name__ == "__main__":
    end, old = sample(21094)
    old_cap, _ = inspect(old, end)
    p = 293
    points, start, _ = make_stage(p)
    assert 2*old[-1] < points[0] + old[0]
    assert points[-1] + old[-1] < 2*points[0]
    previous = -1
    pairs = 0
    for y in points:
        for x in old:
            assert previous < x+y
            previous = x+y
            pairs += 1
    assert previous < start
    print("prefix through", end, "old cap", old_cap, "new p", p,
          "new points", len(points), "all distinct mixed sums", pairs)
    print("uncovered open gap", (2*old[-1], points[0]), "new target start", start,
          "new window histogram from digit pairs", digit_counts(p)[0])
