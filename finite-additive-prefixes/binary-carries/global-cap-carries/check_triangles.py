from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "shared-splits"))
import bases as et
hard_instances = et.hard_instances
toy_class_examples = et.toy_class_examples

def classify(A, p, q, r):
    def rows(i, j):
        return [{v for v in range(j+1)
                 if u+v in A and i+j-u-v in A} for u in range(i+1)]
    xy, xz, yz = rows(p,q), rows(p,r), rows(q,r)
    if any(xz[x] & yz[y] for x in range(p+1) for y in xy[x]):
        return "join"
    X, Y, Z = set(range(p+1)), set(range(q+1)), set(range(r+1))
    while True:
        X1 = {x for x in X if xy[x] & Y and xz[x] & Z}
        Y1 = {y for y in Y if yz[y] & Z and any(y in xy[x] for x in X)}
        Z1 = {z for z in Z if any(z in xz[x] for x in X) and any(z in yz[y] for y in Y)}
        if not (X1 and Y1 and Z1):
            return "empty"
        if (X1,Y1,Z1) == (X,Y,Z):
            return "cycle"
        X,Y,Z = X1,Y1,Z1

for _, A, N, K in [*hard_instances(), *toy_class_examples()]:
    powers = [1<<j for j in range(N.bit_length()) if 2*(1<<j)<=N]
    by = {s: [] for s in ("join","empty","cycle")}
    for t in combinations(powers,3):
        by[classify(set(A),*t)].append(t)
    print(N, [len(v) for v in by.values()], by["cycle"][:1])

# Enumerate every edge after arc consistency for the displayed obstruction.
A = set(next(points for _, points, N, _ in hard_instances() if N == 200))
edges = {(p,q): {(u,v) for u in range(p+1) for v in range(q+1)
                  if u+v in A and p+q-u-v in A}
         for p,q in combinations((1,4,16),2)}
domains = {p:set(range(p+1)) for p in (1,4,16)}
while True:
    reduced = {p:set(V) for p,V in domains.items()}
    for (p,q),rows in edges.items():
        live = [(u,v) for u,v in rows if u in domains[p] and v in domains[q]]
        reduced[p].intersection_update(u for u,v in live)
        reduced[q].intersection_update(v for u,v in live)
    if reduced == domains:
        break
    domains = reduced
expected = {(1,4): {(0,0),(1,4)}, (1,16): {(0,11),(1,5)}, (4,16): {(0,5),(4,11)}}
for (p,q),rows in edges.items():
    actual = {(u,v) for u,v in rows if u in domains[p] and v in domains[q]}
    assert actual == expected[p,q]
    print(p,q,sorted(actual))
