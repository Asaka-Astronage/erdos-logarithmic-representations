"""Find a short separating sum of unit-averaged cover identities."""
import json
import sys
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def cut(m):
    units = [g for g in range(1,m) if gcd(g,m)==1]
    candidates = [list(map(int,row.split())) for row in Path(f'candidates{m}.txt').read_text().splitlines()]
    shapes = sorted({min(tuple(sorted(g*x%m for x in a)) for g in units) for a in candidates})
    tests = sorted({min((g*s%m,g*j%m) for g in units) for s in range(m) for j in range(m)})
    mat = []
    for a in shapes:
        u = np.full(m,-1,dtype=int)
        for x,y in combinations_with_replacement(a,2):
            u[(x+y)%m] += 1
        cols = []
        for s,j in tests:
            cols.append(sum(u[g*s%m] for g in units if g*j%m in a))
        mat.append(cols)
    mat = np.array(mat)
    print(m,'candidates',len(candidates),'orbits',len(shapes),'tests',len(tests),flush=True)
    for allowed in [[i for i,(s,j) in enumerate(tests) if j==0],list(range(len(tests)))]:
        sub = mat[:,allowed]
        res=linprog(np.ones(2*len(allowed)),A_ub=np.hstack([-sub,sub]),b_ub=-np.ones(len(shapes)))
        if not res.success:continue
        for scale in (1,2,3,4,6,12,24,60,120,720,10000):
            w=np.rint(scale*(res.x[:len(allowed)]-res.x[len(allowed):])).astype(int)
            val=sub@w
            if val.min()>0:
                data=dict(m=m,orbits=len(shapes),terms=[[*tests[i],int(v)] for i,v in zip(allowed,w) if v],lower=int(val.min()),upper=int(val.max()))
                print(data)
                Path(f'cut{m}.json').write_text(json.dumps(data)+'\n')
                return
    print('projected cover identities did not separate')

if __name__=='__main__':
    for s in sys.argv[1:]:cut(int(s))
