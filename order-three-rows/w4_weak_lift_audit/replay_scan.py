"""Secondary numerical claims. Compute an ordinary additive pair histogram,
then read it at target minus each point, once per multiplicative target orbit.
The subgroup arithmetic and all counters are local to this audit.
"""
from itertools import combinations_with_replacement
from random import Random
import csv
import numpy as np
from replay import Field, SOURCE, digits, encode, factors, incidence, stats, table


def scan(p,q):
    f = Field(p)
    h = np.array(list(f.orbit(q)))
    n = p**3
    # r2<=q for a set, so uint16 is exact for every entry here.
    pairs = np.zeros(n,dtype=np.uint16)
    for x in h:
        pairs[encode(h+x,p)] += 1  # all indices in this single update are distinct
    assert int(pairs.sum())==q*q
    reps = []
    x = f.one
    for _ in range((n-1)//q):
        reps.append(x)
        x = f.mul(x,f.g)
    reps = np.array(reps)
    count = []
    for start in range(0,len(reps),32):
        diff = reps[start:start+32,None,:]-h
        count.extend(pairs[encode(diff,p)].sum(axis=1).tolist())
    count = np.array(count)
    zero = int(pairs[encode(-h,p)].sum())
    assert q*int(count.sum())+zero==q**3
    holes = q*int((count==0).sum()) + (zero==0)
    # Reps of F_p^* H in the trace dual suffice when gcd(q,p-1)=1.
    from math import gcd
    steps = (n-1)*gcd(q,p-1)//((p-1)*q)
    peak = peak0 = 0
    for normal in reps[:steps]:
        u,v,w = normal
        a,b = f.a,f.b
        # Trace(normal*x) computed from Tr(T^j), j=0..4.
        coef = [3*u-2*a*w, -2*a*v-3*b*w, -2*a*u-3*b*v+2*a*a*w]
        hist = np.bincount((h @ coef)%p,minlength=p)
        peak = max(peak,int(hist.max()))
        hist[0] += 1
        peak0 = max(peak0,int(hist.max()))
    r2 = pairs[encode(reps,p)].astype(np.int64)
    aug = count+3*r2
    aug[0] += 3
    augzero = zero+3*int(pairs[0])+1
    augpair = r2.copy()
    augpair[0] += 2
    result = (holes,zero,max(zero,int(count.max())),int(pairs.max()),int((pairs>6).sum()),peak,
              q*int((aug==0).sum()),max(augzero,int(aug.max())),
              max(int(augpair.max()),int(pairs[0])+1),peak0)
    return result, h


def alteration(p,h):
    keys = [tuple(x) for x in h]
    lookup = {x:i for i,x in enumerate(keys)}
    edges = set()
    for i,x in enumerate(h):
        for j,y in enumerate((-x-h)%p):
            k = lookup.get(tuple(y))
            if k is not None and i<=j<=k:
                edges.add((i,j,k))
    pending = set(edges)
    removed = set()
    while pending:
        degree = np.zeros(len(h),dtype=int)
        for edge in pending:
            for i in set(edge):
                degree[i]+=1
        vertex = int(degree.argmax())
        removed.add(vertex)
        pending = {edge for edge in pending if vertex not in edge}
    kept = h[[i for i in range(len(h)) if i not in removed]]
    _, pure = table(encode(kept,p),p,True)
    assert pure[0]==0
    rng = Random(9303+p)
    shifts = [(0,0,0)]
    holes = digits(np.flatnonzero(pure==0),p)
    results = []
    while len(holes):
        def survivors(k):
            all_shifts = shifts+[tuple(digits(k,p))]
            remaining = holes
            for a,b,c in combinations_with_replacement(all_shifts,3):
                remaining = remaining[pure[encode(remaining-a-b-c,p)]==0]
            return remaining
        k = min(rng.sample(range(1,p**3),16),key=lambda k: len(survivors(k)))
        holes = survivors(k)
        shifts.append(tuple(digits(k,p)))
        union = set(encode(np.concatenate([kept+s for s in shifts]),p))
        result = stats(union,p,True) + incidence(union,p)
        assert result[1]==len(holes)
        results.append((k,result))
    print("alteration",p,"edges/deleted/survivors/holes/peak",
          len(edges),len(removed),len(kept),int((pure==0).sum()),int(pure.max()),"translates",results)
    with (SOURCE/f"zero_{p}.csv").open() as file:
        ref = next(csv.DictReader(file))
    observed = (len(edges),len(removed),len(kept),int((pure==0).sum()),int(pure.max()),results[0][0],
                *results[0][1],len(shifts),*results[-1][1])
    fields = "zero_edges deleted kept kept_miss kept_R3 shift union_size union_miss union_R2 union_R3 union_plane union_line final_labels final_size final_miss final_R2 final_R3 final_plane final_line"
    assert observed==tuple(int(ref[key]) for key in fields.split())


if __name__=="__main__":
    selection = [(p,q) for p in range(11,450) if factors(p)==[p]
                 for q in factors(p*p+p+1) if 4*p<=q<=6*p]
    for p,q in selection+[(191,403),(347,1327)]:
        result,h = scan(p,q)
        print("scan",p,q,result)
        if (p,q) in selection:
            with (SOURCE/f"norm_{p}.csv").open() as file:
                ref = next(csv.DictReader(file))
            assert result==tuple(int(ref[key]) for key in
                        "miss R_zero max_R3 max_R2 pair_targets_above_6 plane plus0_miss plus0_R3 plus0_R2 plus0_plane".split())
        if p in (13,83):
            alteration(p,h)
        if p in (191,347):
            assert result[0]=={191:1494728,347:18579}[p]
    print("PASS: scan window, orbit and incidence tables, both deletion histories, two earlier hole counts.")
