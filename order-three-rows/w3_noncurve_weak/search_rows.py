"""Exact cyclic counts, finite search, and subgroup audit. Run one prime at a time."""
import argparse
import csv
import os
from pathlib import Path
import random
import sys

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "w1_construct"))
import numpy as np
from bench import plane_max
from geometry import Field, prime_factors
from norm_stress import norm_row


def digits(b, p):
    return np.column_stack((b % p, b // p % p, b // p**2))


def encode(x, p):
    return (x % p) @ np.array([1, p, p*p])


def cyclic_counts(b, n):
    pairs = np.bincount(((b[:, None] + b) % n).ravel(), minlength=n)
    triples = np.zeros(n, dtype=np.int64)
    for x in b:
        triples += np.roll(pairs, x)
    assert pairs.sum() == len(b)**2 and triples.sum() == len(b)**3
    return pairs, triples


def count_profile(p, label, parts):
    n = p**3
    b = np.unique(np.concatenate(parts) % n)
    pair, triple = cyclic_counts(b, n)
    samples = {0, n-1, int(triple.argmax()), int(triple.argmin())}
    present = set(map(int, b))
    for v in samples:
        assert triple[v] == sum((v-x-y) % n in present for x in present for y in present)
    points = digits(b, p)
    cap = plane_max(points, p)
    return dict(p=p, family=label, size=len(b), misses=int((triple == 0).sum()),
                max_R3=int(triple.max()), max_R2=int(pair.max()), max_plane=cap)


def bases(p):
    t = np.arange(p)
    n = p**3
    axes = [t, p*t, p*p*t]
    yield "digits", axes
    triangular = [t + p*t**2 + p*p*t**3, p*t + p*p*t**2, p*p*t]
    yield "triangular_raw", triangular
    # Least-residue digits are coupled by four invertible quadratic shears.
    twisted = []
    for part in axes:
        x, y, z = digits(part, p).T.copy()
        x = (x + z*z) % p
        y = (y + x*x) % p
        z = (z + y*y) % p
        x = (x + z*z) % p
        twisted.append(encode(np.column_stack((x, y, z)), p))
    yield "four_shears", twisted
    # Use actual integer overflow in the second digit before rotating the digits.
    raw = digits((t + p*t**2 + p*p*t**3) % n, p)
    yield "rotated_carries", [encode(np.roll(raw, j, axis=1), p) for j in range(3)]
    f = Field(p)
    exponents = f.log[(t*p + 1)*p]
    yield "BC", [exponents]
    rng = random.Random(70302 + p)
    shifts = [0] + rng.sample(range(1,n), 5)
    for k in (3, 4, 5, 6):
        yield f"BC_{k}_translates", [exponents + s for s in shifts[:k]]
    # Independently spread the same B3 set with three different cyclic units.
    units = [u for u in range(1,n) if u % p]
    maps = [(rng.choice(units), rng.randrange(n)) for _ in range(3)]
    hybrid = [(u*exponents + s) % n for u,s in maps]
    yield "BC_3_units", hybrid
    # Add a point aimed at the first hole. Of up to 20 candidates, prefer the
    # one covering most current holes via OLD + OLD + NEW.
    growing = np.unique(np.concatenate(hybrid))
    pair, triple = cyclic_counts(growing, n)
    original_size = len(growing)
    while not triple.all() and len(growing) < original_size + p:
        holes = np.flatnonzero(triple == 0)
        pair_support = np.flatnonzero(pair)
        sample = rng.sample(range(len(pair_support)), min(20, len(pair_support)))
        candidates = (holes[0]-pair_support[sample]) % n
        x = max(candidates, key=lambda v: np.count_nonzero(pair[(holes-v) % n]))
        assert x not in growing
        triple += 3*np.roll(pair, x)
        triple[(growing+2*x) % n] += 3
        triple[3*x % n] += 1
        pair[(growing+x) % n] += 2
        pair[2*x % n] += 1
        growing = np.append(growing, x)
    pair_again, triple_again = cyclic_counts(growing, n)
    assert np.array_equal(pair, pair_again) and np.array_equal(triple, triple_again)
    yield "BC_3_units_repair", [growing]


def line_max(points, p):
    inverses = np.array([0] + [pow(i,-1,p) for i in range(1,p)])
    best = 1
    for point in points:
        delta = (points-point) % p
        delta = delta[np.any(delta != 0, axis=1)]
        pivot = delta[np.arange(len(delta)), (delta != 0).argmax(axis=1)]
        keys = encode(delta*inverses[pivot,None], p)
        best = max(best, 1 + int(np.unique(keys, return_counts=True)[1].max()))
    return best


def field_counts(points, p):
    sums = (points[:,None,:] + points[None,:,:]).reshape(-1,3)
    pairs = np.bincount(encode(sums, p), minlength=p**3).reshape(p,p,p)
    triples = np.zeros_like(pairs)
    for x,y,z in points:
        triples += np.roll(pairs, (z,y,x), axis=(0,1,2))
    assert triples.sum() == len(points)**3
    return pairs, triples


def field_repairs(b, p):
    points = digits(b, p)
    pair, total = field_counts(points, p)
    initial_misses = int((total == 0).sum())
    rng = random.Random(9302 + p)
    while not total.all():
        holes = digits(np.flatnonzero(total.ravel() == 0), p)
        support = np.flatnonzero(pair)
        sampled = rng.sample(range(len(support)), min(20,len(support)))
        choices = (holes[0] - digits(support[sampled], p)) % p
        point = max(choices, key=lambda x: np.count_nonzero(pair.ravel()[encode(holes-x,p)]))
        assert not np.any(np.all(points == point, axis=1))
        points = np.vstack((points, point))
        pair, total = field_counts(points, p)
    b_augmented = encode(points, p)
    cyclic = count_profile(p, "dual_repair", [b_augmented])
    assert cyclic["misses"] == 0
    profile = dict(p=p, initial_field_misses=initial_misses, field_additions=len(points)-len(b),
                size=len(points), cyclic_R3=cyclic["max_R3"], cyclic_R2=cyclic["max_R2"],
                field_misses=int((total == 0).sum()), field_R3=int(total.max()),
                field_R2=int(pair.max()), max_plane=cyclic["max_plane"],
                max_line=line_max(points,p))
    return profile, np.sort(b_augmented)


def subgroup_audit(p, q):
    row = norm_row(p, q)
    # Rebuild the subgroup independently of the discrete-log table. For each
    # choice of the first term divide all terms by it, then count H-orbits.
    f = Field.__new__(Field)
    f.p = p
    f.a, f.b = next((a,b) for a in range(p) for b in range(1,p)
                    if all((t**3+a*t+b) % p for t in range(p)))
    for i in range(1,p**3):
        g = f.power((i%p, i//p%p, i//p**2), (p**3-1)//q)
        if all(f.power(g, q//r) != (1,0,0) for r in prime_factors(q)):
            break
    x = (1,0,0)
    points = []
    for _ in range(q):
        points.append(x)
        x = f.mul(x,g)
    assert x == (1,0,0) and len(set(points)) == q
    h = np.array(points)
    one = np.array([1,0,0])
    def orbits(points):
        key = np.column_stack(f.power(tuple(points.T), q))
        hist = np.bincount(encode(key,p), minlength=p**3)
        hist[0] *= q
        return hist
    pairs = orbits((h+one) % p)
    triples = orbits((one+h[:,None,:]+h).reshape(-1,3) % p)
    assert triples.max() == row["max_R"] and pairs[0] == triples[0] == 0
    assert q*np.count_nonzero(triples) == p**3-1
    augmented = triples + 3*pairs
    augmented[1] += 3
    augmented[0] += 1
    assert q*augmented[1:].sum() + augmented[0] == (q+1)**3
    plus_zero = np.vstack((h, np.zeros(3,dtype=int)))
    row.update(max_R2=int(pairs.max()), plus0_miss=0, plus0_R3=int(augmented.max()),
               plus0_R2=int((pairs + 2*(np.arange(p**3) == 1)
                             + (np.arange(p**3) == 0)).max()),
               plus0_plane=plane_max(plus_zero,p), plus0_line=line_max(plus_zero,p))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=["11","17","23","31","41","109"])
    parser.add_argument("--dual", action="store_true")
    parser.add_argument("--witness", action="store_true", help="print the repaired digit labels")
    args = parser.parse_args()
    p = int(args.case)
    if p == 109:
        rows = [subgroup_audit(109, 571)]
        row = rows[0]
        assert (row["miss"],row["max_R_nonzero"],row["plane"],row["R_zero"]) == (1,267,19,0)
    elif args.dual or args.witness:
        b = next(parts[0] for name, parts in bases(p) if name == "BC_3_units_repair")
        profile, witness = field_repairs(b,p)
        if args.witness:
            print(p, *witness)
            return
        rows = [profile]
    else:
        rows = []
        for label, parts in bases(p):
            row = count_profile(p, label, parts)
            if label in ("digits", "triangular_raw"):
                assert row["misses"] == 0 and row["max_R3"] >= p*p
            if label == "digits":
                assert row["max_plane"] == 2*p-1
            if label == "BC":
                assert row["max_R3"] <= 18
            rows.append(row)
    writer = csv.DictWriter(sys.stdout, fieldnames=rows[0], lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


if __name__ == "__main__":
    main()
