"""Look for exchangeable pair moments in width w on the 19-cycle."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys,json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'05'))
from finite_rows import lift

def search(w):
    m=19
    masks=1+2*np.arange(1<<(m-1))
    valid=[]
    for s in range(m):
        r=sum(masks>>i & masks>>((s-i)%m) & 1 for i in range(m))
        valid.append((r>=1)&(r<=3))
    coords=[0]+[1<<i for i in range(1,m)]+[(1<<i)|(1<<j) for i,j in combinations(range(1,m),2)]
    code=np.array(coords)[:,None]
    mats=[]; domains=[]
    for s in range(m):
        atoms=masks[np.logical_and.reduce([valid[(s-j)%m] for j in range(w)])]
        domains.append(atoms)
        mats.append(csr_matrix((atoms&code)==code,dtype=np.int8))
    cuts=[[0,0,1],[0,1,-1],[1,-1,0]] # a+bp+cz >= 0
    point=np.array([0.27,0.068])
    for step in range(55):
        p,z=map(lambda x:F(float(x)).limit_denominator(10**7),point)
        rhs=[F(1)]+[p]*18+[z]*153
        # Find a dual witness separating the candidate from the full local hull.
        sols=[]; rejected=False
        for s,mat in enumerate(mats):
            opt=linprog(np.array(rhs,float),A_ub=-mat.T,b_ub=np.zeros(mat.shape[1]),bounds=(-1,1),method='highs')
            if opt.fun<-1e-8:
                terms=np.rint(opt.x*1e5).astype(np.int64)
                terms[0]-=(mat.T@terms).min()
                cut=[int(terms[0]),int(sum(terms[1:19])),int(sum(terms[19:]))]
                if np.dot(cut,[1,*point])>=-1e-6: raise AssertionError('invalid rounded cut')
                cuts.append(cut)
                print('cut',step,s,cut,flush=True)
                rejected=True
                break
        if not rejected:
            for mat,atoms in zip(mats,domains):
                opt=linprog(np.zeros(len(atoms)),A_eq=mat,b_eq=np.array(rhs,float),method='highs-ds')
                if not opt.success: raise RuntimeError(opt.message)
                chosen=np.flatnonzero(opt.x>1e-9)
                ww=lift(mat[:,chosen].toarray(),rhs)
                sols.append([[int(a),int(b)] for a,b in zip(atoms[chosen],ww) if b])
            print('found',p,z,flush=True)
            Path(f'cycle19_exchange_{w}.json').write_text(json.dumps(sols,separators=(',',':'))+'\n')
            return
        # Chebyshev center of all cuts, in the plane (p,z).
        c=np.array(cuts,dtype=float)
        a=c[:,1:]
        res=linprog([0,0,-1],A_ub=np.column_stack((-a,np.linalg.norm(a,axis=1))),b_ub=c[:,0],bounds=[(0,1)]*3)
        if not res.success:
            print('exchangeable slice exhausted',flush=True)
            return
        point=res.x[:2]
        print('next',point,flush=True)
if __name__=='__main__': search(int(sys.argv[1]))
