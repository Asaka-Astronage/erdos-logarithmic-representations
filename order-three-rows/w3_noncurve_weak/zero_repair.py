"""Delete points hitting every zero triple, then test additive translates."""
import argparse
import csv
import sys
from collections import Counter
from search_rows import Field, digits, encode, field_counts, line_max, np, plane_max, random


def compute(p, q):
    f = Field(p)
    points = f.val[np.arange(q)*(p**3-1)//q]
    lookup = {tuple(v):i for i,v in enumerate(points)}
    edges = set()
    for i,v in enumerate(points):
        for j,w in enumerate((-v-points[i:]) % p, start=i):
            k = lookup.get(tuple(w))
            if k is not None:
                edges.add(tuple(sorted((i,j,k))))
    unhit = edges.copy()
    deleted = set()
    while unhit:
        degrees = Counter(i for edge in unhit for i in set(edge))
        chosen = max(degrees, key=lambda i: (degrees[i], -i))
        deleted.add(chosen)
        unhit = {edge for edge in unhit if chosen not in edge}
    kept = np.array([v for i,v in enumerate(points) if i not in deleted])
    _, pure = field_counts(kept,p)
    assert pure[0,0,0] == 0
    rng = random.Random(9303+p)
    candidates = rng.sample(range(1,p**3),16)
    # Three copies of either label allow the four sum shifts 0,t,2t,3t.
    def shifted_misses(key):
        t = digits(np.array([key]),p)[0,::-1]
        hole = pure == 0
        for j in (1,2,3):
            hole &= np.roll(pure,tuple(j*t),axis=(0,1,2)) == 0
        return np.count_nonzero(hole)
    key = min(candidates, key=shifted_misses)
    t = digits(np.array([key]), p)[0]
    union = np.unique(np.vstack((kept,(kept+t) % p)),axis=0)
    pair, total = field_counts(union,p)
    miss = np.count_nonzero(total == 0)
    assert miss == shifted_misses(key) and total.max() <= 8*pure.max()
    result = dict(p=p,q=q,zero_edges=len(edges),deleted=len(deleted),kept=len(kept),
                kept_miss=np.count_nonzero(pure == 0),kept_R3=pure.max(),shift=key,
                union_size=len(union),union_miss=miss,union_R3=total.max(),
                union_R2=pair.max(),union_plane=plane_max(union,p),union_line=line_max(union,p))

    shifts = [np.zeros(3, dtype=int), t]
    if miss:
        holes = digits(np.flatnonzero(total.ravel() == 0), p)
        def residual(key):
            test = shifts[:2] + [digits(np.array([key]),p)[0]]
            uncovered = np.ones(len(holes),dtype=bool)
            for i,a in enumerate(test):
                for j in range(i,len(test)):
                    for c in test[j:]:
                        uncovered &= pure.ravel()[encode(holes-a-test[j]-c,p)] == 0
            return int(uncovered.sum())
        key2 = min(rng.sample(range(1,p**3),16),key=residual)
        shifts.append(digits(np.array([key2]),p)[0])
        union = np.unique(np.vstack([(kept+a)%p for a in shifts]),axis=0)
        pair,total = field_counts(union,p)
        assert np.count_nonzero(total == 0) == residual(key2)
    result.update(final_labels=len(shifts),final_size=len(union),
                  final_miss=np.count_nonzero(total == 0),final_R3=total.max(),
                  final_R2=pair.max(),final_plane=plane_max(union,p),
                  final_line=line_max(union,p))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p",type=int, choices=[13,83])
    p = parser.parse_args().p
    row = compute(p,{13:61,83:367}[p])
    writer = csv.DictWriter(sys.stdout,fieldnames=row,lineterminator="\n")
    writer.writeheader()
    writer.writerow(row)
