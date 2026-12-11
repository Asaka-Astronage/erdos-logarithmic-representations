"""Past-aware terminal choices, exact full-target coordinate descent in two planes."""
from itertools import product
from pathlib import Path
import json
import numpy as np

HERE = Path(__file__).resolve().parent
PRIMES = [7, 11, 17, 23, 31]
HEIGHT = 9


def row(p):
    squares = {x*x%p for x in range(p)}
    w = next(w for w in range(1,p) if w not in squares | {p-1,p-3,(-pow(3,-1,p))%p})
    slopes = [1,w,(2*w*pow(1+w,-1,p))%p]
    return np.array(sorted({(x,a*x*x%p) for x in range(p) for a in slopes}))


def coords(d, p, inverse=False):
    # Invertible, fixed modular shears. Code the old integers and decode new rows inversely.
    steps = [(0,2,2),(1,3,3),(2,1,1),(3,0,2),(0,3,1),(1,2,1)]
    d = d.copy()
    for i,j,k in (reversed(steps) if inverse else steps):
        d[:,i] = (d[:,i]+(-k if inverse else k)*d[:,j])%p
    return d


def stage(p, past, mode, unit_mean=False):
    plane = row(p)
    residues = np.unique(past % p**4)
    if unit_mean:
        desired = max(1,round(p**4/len(plane)**2))
        residues = residues[np.linspace(0,len(residues)-1,min(desired,len(residues)),dtype=int)]
    d = coords(np.column_stack([residues//p**i%p for i in range(4)]),p)
    dmask = np.zeros((p,)*4, dtype=np.int16)
    dmask[tuple(d.T)] = 1
    base = np.zeros_like(dmask)
    for h,v in plane:
        base += np.roll(dmask, (h,v), axis=(2,3))
    # All columns are translates of base, in target coordinates (prefix, x, y).
    shifts = [(int(u*u+v*v+u*v)%p) for u,v in plane]
    load = np.zeros((p,)*4, dtype=np.int32)
    for (u,v),s in zip(plane, shifts):
        load += np.roll(base,(u,v,s),axis=(0,1,3))
    before = int(load.max())
    signed = base-np.roll(base,1,axis=3)
    all_gaps = [int(np.count_nonzero(base-np.roll(base,j,axis=3))) for j in range(1,p)]
    all_l2 = [float(np.linalg.norm((base-np.roll(base,j,axis=3)).ravel().astype(float)))/2 for j in range(1,p)]
    accepted = []
    for sweep in range(3 if len(d) else 0):
        changed = 0
        for i in (range(len(plane)) if sweep%2==0 else reversed(range(len(plane)))):
            u,v = plane[i]
            col = np.roll(base,(u,v),axis=(0,1))
            s0 = shifts[i]
            load -= np.roll(col,s0,axis=3)
            # A row outside this set cannot reach even the residual maximum.
            ix = np.where(load >= int(load.max())-int(base.max()))
            prefix, vert = ix[:3], ix[3]
            fixed = load[ix]
            def score(s):
                z = fixed+col[(*prefix,(vert-s)%p)]
                peak = int(z.max())
                return peak,int(np.count_nonzero(z==peak))
            best_s, best = s0,score(s0)
            for s in range(p):
                val = score(s)
                if val < best:
                    best_s,best = s,val
            shifts[i] = best_s
            changed += best_s!=s0
            load += np.roll(col,best_s,axis=3)
        accepted.append(changed)
        if not changed:
            break
    actual = np.vstack([np.column_stack([np.tile(q,(len(plane),1)), (plane+[0,s])%p])
                        for q,s in zip(plane,shifts)])
    dnew = coords(actual,p,inverse=True)
    assert np.array_equal(coords(dnew,p), actual)
    values = dnew @ (p**np.arange(4))
    digitmask = np.zeros_like(dmask)
    digitmask[tuple(actual.T)] = 1
    from scipy.fft import rfftn, irfftn
    check = irfftn(rfftn(dmask)*rfftn(digitmask),s=dmask.shape,axes=(0,1,2,3))
    assert np.max(abs(check-load))<1e-6
    m = p**4
    corrections = [sum(b*p**i for i,b in enumerate(bits,1)) for bits in product((0,1),repeat=3)]
    lifted = np.unique(np.concatenate([(values-c)%m for c in corrections]))
    new = (np.concatenate([lifted+(h+1)*m for h in range(HEIGHT+1)])
           if mode=='full' else values+m)
    data = dict(p=p, targets=m, old=len(past), residues=len(d), mean=float(load.mean()),
                lower=int(np.ceil(load.mean())), fiber_lower=int(np.ceil(load.sum(axis=3).max()/p)), before=before, after=int(load.max()),
                column_max=int(base.max()), column_mass=int(base.sum()), support=int(np.count_nonzero(base)),
                sign1_support=int(np.count_nonzero(signed)), min_signed_support=min(all_gaps),
                min_signed_l2=min(all_l2), max_signed_l2=max(all_l2), changes=accepted,
                shifts=shifts)
    assert int(base.sum())==len(d)*len(plane) and data['after']<=before
    return np.union1d(past,new),data


if __name__=='__main__':
    output={}
    controlled=[]
    for mode in ('full','skeleton'):
        past=np.empty(0,dtype=np.int64)
        data=[]
        for p in PRIMES:
            if mode=='full' and len(past):
                _,control=stage(p,past,'skeleton',unit_mean=True)
                controlled.append(control)
            past,result=stage(p,past,mode)
            data.append(result)
            print(mode,p,result['before'],result['after'],flush=True)
        output[mode]=data
    output['unit_mean_subset']=controlled
    (HERE/'stages.json').write_text(json.dumps(output,indent=1))
