"""Recover the common affine hull, round once inside it, and lift each row."""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import json, sys, gzip
import numpy as np
from scipy.linalg import qr,solve
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from probe import U,V,atoms,coordinates,m
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'05'))
from finite_rows import lift

def reduce_equation(eq,echelon):
    for j in sorted(echelon,reverse=True):
        if j in eq:
            factor=eq[j]
            for k,v in echelon[j].items():
                eq[k]=eq.get(k,0)-factor*v
                if not eq[k]: del eq[k]
    if not eq: return
    j=max(eq)
    assert j>0
    div=eq[j]
    echelon[j]={k:F(v,div) for k,v in eq.items()}

def row_relations(mat):
    # columns are independent. Express each omitted feature in the pivot features.
    r=len(mat[0])
    piv=qr(mat.T.astype(float),mode='economic',pivoting=True)[2]
    others=piv[r:]
    coef=solve(mat[piv[:r]].T,mat[others].T).T
    for j,vec in zip(others,coef):
        nonzero=np.flatnonzero(abs(vec)>1e-7)
        ws=[F(float(vec[k])).limit_denominator(1000000) for k in nonzero]
        den=lcm(*(v.denominator for v in ws))
        vals=[int(v*den) for v in ws]
        arr=mat[piv[nonzero]]
        assert np.array_equal(np.asarray(vals,dtype=object)@arr,den*mat[j].astype(object))
        yield {int(j):F(1), **{int(piv[k]):-v for k,v in zip(nonzero,ws)}}

def restore(name):
    data=json.loads(Path(name+'.json').read_text())
    y=np.r_[1,data['x']]
    echelon={}
    supports={}
    pos={t:i+1 for i,t in enumerate(coordinates)}
    for t,k in pos.items():
        for g in data['group']:
            j=pos[tuple(sorted(g*i%m for i in t))]
            if j!=k: reduce_equation({j:F(1),k:F(-1)},echelon)
    for row in data['rows']:
        ids=np.flatnonzero((U[:,row]==1).all(axis=1))
        A=np.vstack((np.ones(len(ids),dtype=np.int8),V[ids].T))
        fit=linprog(np.zeros(len(ids)),A_eq=csr_matrix(A),b_eq=y,method='highs-ds',
                    options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if not fit.success: raise ValueError((row,fit.message))
        sub=np.flatnonzero(fit.x>1e-9)
        base=A[:,sub].copy()
        supports[tuple(row)]=(ids[sub],base)
        for rel in row_relations(base): reduce_equation(rel,echelon)
    print(name,'rows',len(supports),'affine restrictions',len(echelon),flush=True)
    for digits in (6,9,12):
        exact=[F(round(v*10**digits),10**digits) for v in y]
        for j,e in sorted(echelon.items()):
            exact[j]=-sum(val*exact[k] for k,val in e.items() if k!=j)
        assert max(abs(float(a)-b) for a,b in zip(exact,y))<0.01
        laws=[]
        try:
            for row,(ids,base) in supports.items():
                weights=lift(base,exact)
                laws.append([list(row), [[int(atoms[i]),int(w)] for i,w in zip(ids,weights) if w]])
        except ArithmeticError:
            print('failed to fit at rounding',digits,flush=True)
            continue
        with gzip.open(name+'_exact.json.gz','wt') as f:
            json.dump(dict(group=data['group'],moments=[str(v) for v in exact],laws=laws),f,separators=(',',':'))
        return
    raise ValueError('no exact fit')
if __name__=='__main__':
    for name in sys.argv[1:]:restore(name)
