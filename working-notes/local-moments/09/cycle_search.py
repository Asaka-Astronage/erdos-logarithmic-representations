"""Find a row at target 1 with unit-invariant pair marginals for prime modulus."""
import itertools
import json
import sys
from math import gcd, lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "02"))
from exact_laws import basic_solution


def solve(m):
    assert all(gcd(a, m) == 1 for a in range(1, m))
    points = range(1, m)
    def banned(a, b):
        return (a+b)%m == 0 or (2*a-b)%m == 0 or (2*b-a)%m == 0
    masks = [0]
    for a in points:
        conflicts = sum(1 << b for b in points if banned(a,b))
        masks += [x | (1 << a) for x in masks if not conflicts & x]
    masks = np.array([x | 1 for x in masks])
    r = sum(((masks >> i) & 1) * ((masks >> ((1-i)%m)) & 1) for i in range(m))
    valid = masks[(1 <= r) & (r <= 2)]
    coords = [(a,) for a in points] + [(a,b) for a,b in itertools.combinations(points,2) if not banned(a,b)]
    rows, names = [], []
    canonical = {}
    for c in coords:
        orbit = min(tuple(sorted(a*g % m for a in c)) for g in points)
        bits = sum(1 << a for a in c)
        vals = ((valid & bits) == bits).astype(np.int8)
        if orbit not in canonical:
            canonical[orbit] = vals
        else:
            rows.append(vals-canonical[orbit])
            names.append([bits,sum(1 << a for a in orbit)])
    rows = np.array(rows)
    rhs = np.zeros(len(rows)+1,dtype=int)
    rhs[0] = 1
    mat = np.vstack([np.ones(len(valid),dtype=np.int8),rows])
    res = linprog(np.zeros(len(valid)), A_eq=csc_matrix(mat), b_eq=rhs,method='highs-ds')
    data = dict(m=m)
    print(m, 'masks',len(masks),'row1',len(valid),res.message,flush=True)
    if res.success:
        support=np.flatnonzero(res.x>1e-9)
        ws=basic_solution(mat[:,support].astype(int),rhs)
        den=lcm(*(x.denominator for x in ws))
        data['law']=[[int(valid[i]),int(w*den)] for i,w in zip(support,ws) if w]
    else:
        assert res.status == 2
        # Bound all potential coefficients and maximize worst-column separation.
        M=csc_matrix(np.column_stack([-rows.T,np.ones(len(valid))]))
        res=linprog(np.r_[np.zeros(len(rows)),-1],A_ub=M,b_ub=np.zeros(len(valid)),bounds=[(-1,1)]*len(rows)+[(0,None)])
        assert res.success and res.x[-1]>1e-9
        for scale in (1,10,100,1000,10**5):
            coeff=np.rint(res.x[:-1]*scale).astype(int)
            minimum=int((coeff@rows).min())
            if minimum>0:
                data['cut']=[[*name,int(v)] for name,v in zip(names,coeff) if v]
                data['min']=minimum
                break
        assert 'cut' in data
    Path(f'cycle_{m}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')

if __name__=='__main__':
    for arg in sys.argv[1:]:
        solve(int(arg))
