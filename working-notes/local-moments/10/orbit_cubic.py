"""Separate triangular size and forbidden-triple supports using averaged singleton identities."""
from math import gcd
from itertools import combinations_with_replacement
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from residue_support import enumerate_shapes

def search(m,k):
    group=[g for g in range(1,m) if gcd(g,m)==1]
    atoms=[set(a) for a in enumerate_shapes(m,k) if len(a)==k]
    reps={min(tuple(sorted(x*g%m for x in a)) for g in group) for a in atoms}
    terms=sorted({min((s*g%m,j*g%m) for g in group) for s in range(m) for j in range(m)})
    rows=[]
    for rep in sorted(reps):
        a=set(rep)
        u=[0]*m
        for i,j in combinations_with_replacement(rep,2):u[(i+j)%m]+=1
        rows.append([sum((u[s*g%m]-1) for g in group if j*g%m in a) for s,j in terms])
    mat=np.array(rows)
    print(m,'size supports / orbits / tests',len(atoms),*mat.shape,flush=True)
    res=linprog(np.ones(2*len(terms)),A_ub=np.hstack([-mat,mat]),b_ub=-np.ones(len(reps)),method='highs')
    if not res.success:
        print(res.message);return
    v=res.x[:len(terms)]-res.x[len(terms):]
    for scale in [1,2,3,6,12,24,120,1000,10000]:
        weights=np.rint(v*scale).astype(int)
        low=int((mat@weights).min())
        if low>0:
            data=dict(m=m,k=k,minimum=low,terms=[[*c,int(w)] for c,w in zip(terms,weights) if w])
            print(data,flush=True)
            Path('orbit45.json').write_text(json.dumps(data)+'\n')
            return
if __name__=='__main__':search(45,9)
