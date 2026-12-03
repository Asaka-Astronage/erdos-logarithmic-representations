"""Enumerate small occupied trees with the origin inside or on a cell."""
from itertools import combinations
from collections import Counter


def is_sidon(items):
    differences = [b-a for a, b in combinations(sorted(items), 2)]
    return len(set(differences)) == len(differences)


def verify(end=11):
    trees = windows = crossings = 0
    for mask in range(1, 1 << (end+1)):
        points = [n for n in range(end+1) if mask >> n & 1]
        cap = max(Counter(a+b for a in points for b in points).values())
        for step in (3, 4, 5):
            for offset in range(step):
                rows = {}
                for a in points:
                    row, child = divmod(a-offset, step)
                    rows.setdefault(row, set()).add(child)
                if not is_sidon(rows) or not all(is_sidon(v) for v in rows.values()):
                    continue
                trees += 1
                for y in range(1, end+1):
                    size = 1 if y < step else step
                    parent_size = step if y < step else None
                    bound_y = min(end, parent_size) if parent_size else end
                    parent_ids = {((a-offset)//parent_size if parent_size else 0)
                                  for a in range(bound_y+1)}
                    assert len(parent_ids) <= 2
                    base_row = (-offset)//size
                    classes = []
                    for parent in parent_ids:
                        classes.append({(a-offset)//size-base_row for a in points
                                        if (not parent_size or (a-offset)//parent_size == parent)
                                        and (a-offset)//size >= base_row})
                    assert all(is_sidon(cls) for cls in classes)
                    digits = set.union(*classes)
                    q = sum(i <= y/size+1 for i in digits)
                    small = [a for a in points if a <= y]
                    assert len(small)**2 <= cap*(2*size-1)*q*q
                    for a in small:
                        assert (a-offset)//size-base_row in digits
                    windows += 1
                    crossings += len(parent_ids) == 2
    print("admissible trees", trees, "cutoffs", windows, "two-parent cases", crossings)


if __name__ == "__main__":
    verify()
