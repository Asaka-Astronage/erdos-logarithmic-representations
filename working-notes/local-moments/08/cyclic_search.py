"""Separate row zero from a chosen target modulo 25 under unit symmetries."""
from itertools import combinations
from math import gcd
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

MOD = 25
UNITS = [t for t in range(1, MOD) if gcd(t, MOD) == 1]
TARGET = int(sys.argv[1]) if len(sys.argv)>1 else 1
STAB = [t for t in UNITS if t * TARGET % MOD == TARGET]


def image(mask, unit):
    return sum(1 << (i * unit % MOD) for i in range(MOD) if mask >> i & 1)


def source_sets():
    # Recursively add the largest positive site, pruning forbidden triples.
    forbidden = [[] for _ in range(MOD)]
    for i,j in combinations(range(1,MOD),2):
        s = (i+j) % MOD
        if s:
            sites = sorted((i,j,s))
            forbidden[sites[-1]].append((1 << sites[0]) | (1 << sites[1]))
    masks = [1]
    for i in range(1,MOD):
        masks += [a | (1 << i) for a in masks if all(a & b != b for b in forbidden[i])]
    return masks


def reps(masks, target, group):
    seen = set()
    out = []
    for a in masks:
        if a in seen:
            continue
        orb = [image(a,t) for t in group]
        seen.update(orb)
        r = sum((a>>i & 1) * (a>>((target-i)%MOD) & 1) for i in range(MOD))
        if 1 <= r <= 3:
            out.append(a)
    return np.array(out,dtype=np.int32)


def columns(atoms, code_orbits):
    return np.column_stack([sum(((atoms & v)==v).astype(np.int16) for v in o) for o in code_orbits])


def main():
    masks = source_sets()
    first = reps(masks,TARGET,STAB)
    zero = reps(masks,0,UNITS)
    print('Schur-free, target representatives:',len(masks),len(first),len(zero),flush=True)
    codes = [0]+[sum(1<<i for i in c) for d in (1,2,3) for c in combinations(range(1,MOD),d)]
    base = sorted({min(image(c,g) for g in STAB) for c in codes})
    def orbits(group):
        return [[image(c,g) for g in group] for c in base]
    A = columns(first,orbits(STAB)) * (len(UNITS)//len(STAB))
    B = columns(zero,orbits(UNITS))
    # Price violated inequalities, keeping the discovery LP small.
    mat = np.vstack([A,-B])
    rhs = np.r_[np.zeros(len(A)), np.ones(len(B))]
    chosen = np.r_[np.arange(0,len(A),137),len(A)+np.arange(0,len(B),19)]
    for epoch in range(150):
        active = mat[chosen].astype(float)
        res = linprog(np.ones(2*len(base)),A_ub=np.c_[-active,active],b_ub=-rhs[chosen],
                      method='highs',options={'time_limit':150})
        if not res.success:
            print(res.message,flush=True)
            return
        vals = res.x[:len(base)]-res.x[len(base):]
        slack = mat @ vals - rhs
        bad = np.where(slack < -1e-6)[0]
        print(epoch,len(chosen),len(bad),flush=True)
        if not len(bad):
            for scale in (1,2,10,100,1000,10000,1000000):
                z = np.rint(scale*vals).astype(np.int64)
                # the constant represents 20 times the chosen coefficient
                fmin = int((A @ z).min())
                gmax = int((B @ z).max())
                if fmin > gmax:
                    out = dict(mod=MOD,target=TARGET,terms=[[c,int(v)] for c,v in zip(base,z) if v],
                               first_min=fmin,zero_max=gmax)
                    Path('mod25_cut.json').write_text(json.dumps(out)+'\n')
                    print(fmin,gmax,len(out['terms']),flush=True)
                    return
            raise ValueError('integer separation failed')
        ranked = bad[np.argsort(slack[bad])]
        chosen = np.unique(np.r_[chosen,ranked[:150],ranked[::max(1,len(ranked)//150)]])
if __name__ == '__main__':
    main()
