"""Find a separating quadratic on a single unit orbit of two-target rows."""
from itertools import combinations
from pathlib import Path
from fractions import Fraction
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "05"))
from finite_rows import lift

import numpy as np
from scipy.optimize import linprog

def solve(m):
    assert all(m % d for d in range(2, int(m**0.5)+1))
    units = list(range(1,m))
    def moved(pair,g):
        return tuple(sorted(g*i%m for i in pair))
    bad = {tuple(sorted((i,j))) for i in units for j in (-i%m,2*i%m)}
    masks = [1]
    for i in units:
        banned = sum(1 << j for j in range(1,i) if (j,i) in bad)
        masks += [a|(1<<i) for a in masks if not a & banned]
    masks = np.array(masks)
    coords = [(i,) for i in units]+[c for c in combinations(units,2) if c not in bad]
    roots = {c:min(moved(c,g) for g in units) for c in coords}
    def bit(c):
        return sum(1<<i for i in c)
    vals = {c:((masks&bit(c))==bit(c)).astype(np.int8) for c in coords}
    keys = [c for c in coords if c!=roots[c]]
    features = np.array([vals[c]-vals[roots[c]] for c in keys],dtype=np.int8)
    reps = {s:sum((masks>>i)&(masks>>((s-i)%m))&1 for i in range(m)) for s in units}
    certificates = {}
    for t in range(2,m):
        if t>pow(t,-1,m): continue
        ok = (reps[1]>0)&(reps[1]<=2)&(reps[t]>0)&(reps[t]<=2)
        mat=features[:,ok]
        res=linprog(np.r_[np.zeros(len(keys)),-1],A_ub=np.column_stack((-mat.T,np.ones(ok.sum()))),
                    b_ub=np.zeros(ok.sum()),bounds=[(-1,1)]*len(keys)+[(None,None)],method='highs')
        print(m,t,int(ok.sum()),res.fun,flush=True)
        if res.fun < -1e-7:
            # Minimize the coefficient norm subject to margin >= 1.
            l1=linprog(np.ones(2*len(keys)),A_ub=np.column_stack((-mat.T,mat.T)),b_ub=-np.ones(ok.sum()))
            for scale in [1,2,4,6,12,24,60,120,1000,10000]:
                co=np.rint((l1.x[:len(keys)]-l1.x[len(keys):])*scale).astype(int)
                margin=int((co@mat).min())
                if margin<=0: continue
                terms=[[list(c),list(roots[c]),int(v)] for c,v in zip(keys,co) if v]
                data=dict(m=m,t=t,margin=margin,terms=terms)
                certificates[t]=data
                print('cut',len(terms),margin,flush=True)
                break
            assert t in certificates
        else:
            matrix = np.vstack((np.ones(ok.sum(),dtype=np.int8), mat))
            rhs = [Fraction(1)] + [Fraction(0)]*len(keys)
            fit=linprog(np.zeros(ok.sum()),A_eq=matrix,b_eq=np.array(rhs,float),method='highs-ds')
            assert fit.success
            ids=np.flatnonzero(fit.x>1e-9)
            weights=lift(matrix[:,ids],rhs)
            certificates[t]=dict(law=[[int(a),int(w)] for a,w in zip(masks[ok][ids],weights) if w])
    Path(f'cycle{m}.json').write_text(json.dumps(certificates,separators=(',',':'))+'\n')

if __name__=='__main__':
    for m in sys.argv[1:]: solve(int(m))
