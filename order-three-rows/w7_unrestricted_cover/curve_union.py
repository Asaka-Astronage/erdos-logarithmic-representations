"""Construct and certify finite instances of the affine moment-curve variance bound."""
import json
import itertools
from math import floor
import numpy as np
from scipy import fft
from scaling import HERE, stats, direct

def det(m):
    return int(m[0] @ np.cross(m[1],m[2]))

def frames_ok(matrices,p):
    for a,b in itertools.permutations(matrices,2):
        if np.dot(np.cross(a[:,1],a[:,2]),b[:,2]) % p == 0:
            return False
    return all(det(np.array([a[:,2],b[:,2],c[:,2]])) % p
               for a,b,c in itertools.combinations(matrices,3))

def search(p,c):
    k = int(c*p+.5)
    sizes = [p]*(k//p) + ([k%p] if k%p else [])
    rng = np.random.default_rng(771940+p*1000+k)
    goal = 6*(k/p)**3 - .5*sum((s/p)**6 for s in sizes)
    for attempt in itertools.count(1):
        ms = []
        for _ in sizes:
            while True:
                m = rng.integers(p,size=(3,3))
                if det(m)%p:
                    break
            ms.append(m)
        if not frames_ok(ms,p):
            continue
        shifts = rng.integers(p,size=(len(sizes),3))
        parts = []
        for s,m,u in zip(sizes,ms,shifts):
            t = np.arange(s)
            parts.append((np.column_stack((t,t*t,t**3))@m.T+u)%p)
        pts = np.concatenate(parts)
        f = np.zeros((p,)*3,dtype=np.int8)
        f[tuple(pts.T)] = 1
        if f.sum() != k:
            continue
        g = fft.rfftn(f)
        approx = fft.irfftn(g**3,s=f.shape)
        if approx.var() > goal:
            continue
        _,pair,r = direct(pts,p)
        assert np.max(abs(approx-r)) < 1.e-5 and r.var() <= goal
        normals = np.array([(1,a,b) for a,b in itertools.product(range(p),repeat=2)]+
                           [(0,1,a) for a in range(p)]+[(0,0,1)])
        cap = max(np.bincount(pts@n%p).max() for n in normals)
        return dict(p=p,k=k,c=c,sizes=sizes,attempt=attempt,matrices=[m.tolist() for m in ms],
                    translations=shifts.tolist(),goal=goal,**stats(r),pair_peak=int(pair.max()),
                    plane_cap=int(cap))

if __name__ == '__main__':
    with (HERE/'curve_union.jsonl').open('w') as out:
        for p in (17,31,61,97):
            for c in (2.5,3,4):
                row = search(p,c)
                out.write(json.dumps(row)+'\n')
                out.flush()
                print(p,c,row['attempt'],row['holes'],flush=True)
