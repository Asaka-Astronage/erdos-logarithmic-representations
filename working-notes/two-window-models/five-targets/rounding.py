"""Check row loads by enumerating one choice per group (four choices each)."""
from collections import Counter
from itertools import combinations, product
from random import Random

triples=list(product(range(4),range(4,8),range(8,12)))
choices=[sum(1<<i for i in t) for t in triples]

count=bad_selections=0
for rows in combinations(range(64),3):
    masks=[choices[i] for i in rows]
    if masks[0]&masks[1]&masks[2]:
        continue
    # Load three occurs precisely on the assignment belonging to that row.
    assert any(all((m&c).bit_count()<=2 for m in masks) for c in choices)
    count+=1
    bad_selections+=len(rows)
print('three-row uniform tables, degree <=2, feasible:',count,'bad individual assignments:',bad_selections)
rng=Random(128)
minimum=Counter()
for _ in range(2000):
    groups=[]
    for start in (0,4,8):
        column=list(range(start,start+4))*2
        rng.shuffle(column)
        groups.append(column)
    rows=[sum(1<<v for v in row) for row in zip(*groups)]
    # Every column has degree two counting the labelled rows. Each row has load 3/4.
    minimum[min(max((r&c).bit_count() for r in rows) for c in choices)]+=1
print('eight-row tables, minimum attainable maximum load:',sorted(minimum.items()))
assert all(d<=2 for d in minimum)
assert all(max((r&c).bit_count() for r in choices)==3 for c in choices)
assert all(sum(i in row for row in triples)==16 for i in range(12))
print('full table: 64 / 64 assignments overloaded, fractional load 3/4, column degree 16')
