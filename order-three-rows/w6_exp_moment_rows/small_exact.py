"""Complete orientation-mask search for p=3, minimizing the largest factor plane."""
from collections import deque
from itertools import combinations
import json
from pathlib import Path
import numpy as np
from rows import Space


def solve(s, m, cap):
    frame = [0, 1, 3, 9]
    remaining = sorted(set(range(27))-set(frame))
    packed = 1 << np.arange(len(s.dirs))
    reps = {}
    for extras in combinations(remaining, 3*m-len(frame)):
        row = np.array([*frame, *extras])
        counts = s.counts(row)
        if counts.max() <= cap:
            mask = int((np.ptp(counts, axis=1) == 0) @ packed)
            reps.setdefault(mask, row)
    # Coordinate swaps, a transvection and a sign generate GL(3,3).
    xyz = s.points
    shear = xyz.copy()
    shear[:, 0] = (xyz[:, 0]+xyz[:, 1]) % 3
    transforms = [a @ s.weights for a in
                  [xyz[:, [1, 0, 2]], xyz[:, [0, 2, 1]], shear, xyz*[2, 1, 1] % 3]]
    todo = deque(reps)
    while todo:
        row = reps[todo.popleft()]
        for perm in transforms:
            nr = perm[row]
            mask = int((np.ptp(s.counts(nr), axis=1) == 0) @ packed)
            if mask not in reps:
                reps[mask] = nr
                todo.append(mask)
    full = (1 << len(packed))-1
    # Store a realizable mask containing each query mask, if there is one.
    sup = [None]*(full+1)
    for mask in reps:
        sup[mask] = mask
    for bit in packed.tolist():
        for mask in range(full+1):
            if not mask & bit and sup[mask] is None:
                sup[mask] = sup[mask | bit]
    for a in reps:
        for b in reps:
            c = sup[full ^ (a|b)]
            if c is not None:
                fs = [reps[i] for i in (a, b, c)]
                mets = s.characterize(fs)
                assert mets["cross"] == [m**3]*2 and max(mets["Pf"]) <= cap
                return dict(cap=cap, masks=len(reps), feasible=True,
                            factors=[f.tolist() for f in fs], metrics=mets)
    return dict(cap=cap, masks=len(reps), feasible=False)


if __name__ == "__main__":
    out = {}
    for m in (2, 3):
        out[m] = []
        for cap in range(m+1, 3*m):
            r = solve(Space(3), m, cap)
            print(m, cap, r["masks"], r["feasible"], flush=True)
            out[m].append(r)
            if r["feasible"]:
                break
    Path(__file__).with_name("small_exact.json").write_text(json.dumps(out, indent=1)+"\n")
