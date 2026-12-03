"""Separate the order-three family and restore exact orbit cancellation."""
import json
from itertools import combinations
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import block_diag, csr_matrix, hstack, vstack
from probe import P,m,V,coordinates,U

def generate():
    H=[1,7,11]
    def rep(x):
        return min(tuple(sorted(i*g%m for i in x)) for g in H)
    rows=sorted({rep(t) for t in combinations(P,2) if t[0]*4%m!=t[1] and t[1]*4%m!=t[0]}|{(1,4)})
    roots=sorted({rep(c) for c in coordinates})
    groups=np.array([roots.index(rep(c)) for c in coordinates])
    d=len(coordinates)
    projections=[]; evaluations=[]
    for row in rows:
        vals=V[(U[:,list(row)]==1).all(axis=1)]
        evaluations.append(vals.astype(np.int64))
        projections.append(csr_matrix(np.column_stack((vals,np.ones(len(vals)))).T))
    n=len(rows)
    # Maximize the minimum local margins; common nonconstant coefficients cancel.
    common=np.zeros((len(roots),d+1))
    common[groups,np.arange(d)]=1
    mat=vstack([csr_matrix(common)]).tocsr()
    fit=linprog(np.tile(np.r_[np.zeros(d),1],n),A_eq=hstack([mat]*n),b_eq=np.zeros(len(roots)),
                A_ub=-block_diag(projections,format='csr').T,
                b_ub=np.zeros(sum(len(a) for a in evaluations)),
                bounds=[(-1,1)]*(d+1)*n,method='highs-ipm',options={'run_crossover':'off'})
    assert fit.success and fit.fun < -1e-7
    for scale in [128,2048,32768,2**20,2**26]:
        co=np.rint(fit.x.reshape(n,d+1)[:,:d]*scale).astype(np.int64)
        for g in range(len(roots)):
            ids=np.flatnonzero(groups==g)
            delta=co[:,ids].sum()
            co[0,ids[0]]-=delta
        mins=[int((vals@c).min()) for vals,c in zip(evaluations,co)]
        if sum(mins)>0: break
    else: raise ArithmeticError('rounding failed')
    out={'group':H,'laws':[[row,-v,[[i+1,int(w)] for i,w in enumerate(c) if w]] for row,v,c in zip(rows,mins,co)]}
    print('rows',n,'scale',scale,'sum of constant terms after expanding',-len(H)*sum(mins))
    Path('order3_cut.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':generate()
