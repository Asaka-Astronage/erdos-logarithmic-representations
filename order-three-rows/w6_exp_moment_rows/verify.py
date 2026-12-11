"""Independent integer convolution, plane, and p=3 cap certificates."""
import itertools
import json
import math
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent


def convolve(fs, p):
    vector = np.zeros((p,)*3, dtype=np.int64)
    vector[0, 0, 0] = 1
    for f in fs:
        next_vector = np.zeros_like(vector)
        for i in f:
            next_vector += np.roll(vector, np.unravel_index(i, vector.shape), axis=(0, 1, 2))
        vector = next_vector
    return vector


def planes(ids, p):
    xyz = [np.unravel_index(i, (p,)*3) for i in ids]
    normals = [(i, j, 1) for i in range(p) for j in range(p)]
    normals += [(i, 1, 0) for i in range(p)]+[(1, 0, 0)]
    return np.array([np.bincount([sum(int(a)*int(b) for a, b in zip(x, v)) % p
                                  for x in xyz], minlength=p) for v in normals])


def verify_row(ids, p, info):
    assert len(set(ids)) == info["k"] == len(ids)
    f = convolve([ids]*3, p)
    assert np.bincount(f.ravel()).tolist() == info["hist"]
    assert int(np.count_nonzero(f == 0)) == info["holes"] and int(f.max()) == info["T"]
    assert int(convolve([ids]*2, p).max()) == info["S"]
    assert int(planes(ids, p).max()) == info["P"]
    peak = info["T"]
    assert abs(peak + math.log(np.exp(f-peak).mean()) - info["log_mgf_1"]) < 1e-10


def verify_exact(factors, info, p, m):
    assert all(len(set(f)) == m*p for f in factors)
    assert np.all(convolve(factors, p) == m**3)
    ps = [planes(f, p) for f in factors]
    zs = [np.all(h == m, axis=1) for h in ps]
    assert np.all(np.logical_or.reduce(zs)) and info["missing_dirs"] == 0
    assert [int(h.max()) for h in ps] == info["Pf"]
    assert [int(z.sum()) for z in zs] == info["Z"]
    for h in ps:
        assert p * ((h-m)**2).sum() == m*p**4-m*m*p*p
    verify_row(sorted(set().union(*factors)), p, info["union"])


def p3_masks(m):
    # Every factor may separately be translated to contain 0. Enumerate the
    # other points directly, independently of the frame/orbit proof.
    xyz = np.array(list(itertools.product(range(3), repeat=3)))
    normals = np.array([v for v in xyz if next((z for z in v if z), 0) == 1])
    projections = xyz @ normals.T % 3
    caps = range(m+1, 5 if m == 2 else 7)
    observed = {c: set() for c in caps}
    for block in itertools.batched(itertools.combinations(range(1, 27), 3*m-1), 2048):
        # origin supplies one bin-zero point to all normals
        bins = projections[np.array(block)]
        zero = (bins == 0).sum(axis=1) + 1
        one = (bins == 1).sum(axis=1)
        two = 3*m-zero-one
        maximum = np.maximum(np.maximum(zero, one), two).max(axis=1)
        z = ((zero == m) & (one == m)) @ (1 << np.arange(13))
        for cap in caps:
            observed[cap].update(np.unique(z[maximum <= cap]).tolist())
    for cap, masks in observed.items():
        pairs = {a | b for a in masks for b in masks}
        feasible = any(a | b == 8191 for a in pairs for b in masks)
        yield cap, len(masks), feasible


if __name__ == "__main__":
    rows = json.loads((ROOT / "rows.json").read_text())
    for r in rows:
        verify_row(r["free"]["points"], r["p"], r["free"])
        verify_exact(r["exact"]["factors"], r["exact"]["best"], r["p"], r["m"])
    finite = json.loads((ROOT / "small_exact.json").read_text())
    for m in (2, 3):
        for (cap, masks, feasible), certificate in zip(p3_masks(m), finite[str(m)], strict=True):
            assert (cap, masks, feasible) == tuple(certificate[k] for k in ("cap", "masks", "feasible"))
            if feasible:
                verify_exact(certificate["factors"], certificate["metrics"], 3, m)
            print("p=3 independent enumeration", m, cap, masks, feasible)
    for r in json.loads((ROOT / "cap_search.json").read_text()):
        if "factors" in r:
            verify_exact(r["factors"], r["metrics"], r["p"], r["m"])
    print("Verified all 10 unrestricted and 10 colored walk witnesses, cap certificates, and MILP incumbents.")
