"""Check the injective compression and its loss in the ordered cap."""
from collections import Counter, defaultdict


def compress(points, q, width):
    blocks = defaultdict(list)
    for a in sorted(points):
        blocks[a // (q*width)].append(a)
    image = {}
    for j, block in blocks.items():
        assert len(block) <= width
        occupied = {}
        duplicates = []
        for a in block:
            cell = a // q
            if cell in occupied:
                duplicates.append(a)
            else:
                occupied[cell] = a
                image[a] = cell
        free = (b for b in range(j*width, (j+1)*width) if b not in occupied)
        for a, b in zip(duplicates, free):
            image[a] = b
    assert len(image) == len(set(image.values())) == len(points)
    return image


def verify(points, q, width):
    image = compress(points, q, width)
    target = set(image.values())
    assert {a//q for a in points} <= target
    assert all(abs(a-q*b) < q*width for a, b in image.items())
    before = Counter(a+b for a in points for b in points)
    after = Counter(a+b for a in target for b in target)
    for s in before:
        if s % q == q-1:
            assert s//q in after
    for n, v in after.items():
        assert v <= sum(k for s, k in before.items() if abs(s-q*n) < 2*q*width)
    return max(after.values(), default=0)


if __name__ == "__main__":
    from prefix import sample
    count = 0
    for mask in range(1 << 11):
        points = [i for i in range(11) if (mask >> i) & 1]
        for q in (2, 3, 5):
            # Exact finite block capacity also suffices; exercise multiple blocks.
            width = 4
            largest = max(Counter(a//(q*width) for a in points).values(), default=0)
            if largest <= width:
                verify(points, q, width)
                count += 1
    print("exhaustive feasible set/block parameters", count)
    end, points = sample(21094)
    for q in (2, 3, 5):
        width = 2*q*9
        image = compress(points, q, width)
        cap = verify(points, q, width)
        reps = Counter(a+b for a in image.values() for b in image.values())
        first_hole = next(n for n in range(2*max(image.values())+2) if n not in reps)
        print("prefix", end, "q", q, "block width", width, "source cap", 9,
              "image cap", cap, "covered through", first_hole-1,
              "cap witness", min(n for n in reps if reps[n] == cap))
