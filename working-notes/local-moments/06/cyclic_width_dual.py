"""Price window columns and construct an integer separator for free cyclic pair moments."""
from itertools import combinations
from math import gcd
from pathlib import Path
import json,sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import hstack,block_diag,coo_matrix,eye,csr_matrix

def search(w):
    m=19
    masks=1+2*np.arange(1<<(m-1))
    valid=[]
    for s in range(m):
        count=sum(masks>>i & masks>>((s-i)%m) & 1 for i in range(m))
        valid.append((count>0)&(count<=3))
    valid=np.array(valid)
    coords=[(i,) for i in range(1,m)]+list(combinations(range(1,m),2))
    def orbit(c):
        return min(c,tuple(sorted((-i)%m for i in c)))
    keys=sorted(set(map(orbit,coords)))
    ids=np.array([keys.index(orbit(c)) for c in coords])
    codes=np.array([sum(1<<i for i in c) for c in coords])[:,None]
    ends=[s for s in range(m) if s<=(w-1-s)%m]
    mats=[]; pool=[]; picked=[]
    rng=np.random.default_rng(71)
    for s in ends:
        good=np.flatnonzero(valid[[(s-i)%m for i in range(w)]].all(axis=0))
        arr=masks[good]
        mat=np.vstack((np.ones(len(arr),np.int8),((arr&codes)==codes).astype(np.int8)))
        mats.append(mat);pool.append(arr)
        scores=valid[:,good].sum(axis=0)+rng.random(len(arr))
        picked.append(set(np.argsort(scores)[-160:].tolist()))
    height=len(coords)+1; b=np.tile([1]+[0]*len(coords),len(ends))
    r=[j*height+i+1 for j in range(len(ends)) for i in range(len(coords))]
    g=coo_matrix(([-1]*len(r),(r,np.tile(ids,len(ends)))),shape=(len(b),len(keys)))
    slacks=eye(len(b),format='csc')[:,::height]
    for it in range(40):
        subset=[sorted(row) for row in picked]
        cols=block_diag([csr_matrix(mat[:,ix]) for mat,ix in zip(mats,subset)])
        sysmat=hstack([g,cols,slacks],format='csc')
        cost=np.r_[np.zeros(sysmat.shape[1]-len(ends)),np.ones(len(ends))]
        res=linprog(cost,A_eq=sysmat,b_eq=b,bounds=[(None,None)]*len(keys)+[(0,None)]*(len(cost)-len(keys)),method='highs-ipm',options={'time_limit':70})
        print(w,it,sum(map(len,picked)),res.message,res.fun,flush=True)
        if not res.success: return
        if res.fun<1e-8:
            if w==8: recover(mats,pool,g,cols,ids,coords,ends,m,w,b)
            return
        dual=-res.eqlin.marginals.reshape(len(ends),height)
        for scale in [100,10000,1000000]:
            rounded=np.rint(scale*dual).astype(np.int64)
            for key in range(len(keys)):
                js=np.flatnonzero(ids==key)+1
                rounded[-1,js[-1]]-=rounded[:,js].sum()
            for co,mat in zip(rounded,mats):
                co[0]=0
                co[0]=-(co@mat).min()
            if sum(rounded[:,0])<0:
                out={}
                for s,co in zip(ends,rounded):
                    out[s]=[[int(v),int(c)] for v,c in zip([0,*codes[:,0]],co) if c]
                Path(f'cycle19_free_cut_{w}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
                print('exact',sum(rounded[:,0]),flush=True)
                return
        for j,(mat,co) in enumerate(zip(mats,dual)):
            values=co@mat
            needed=np.flatnonzero(values< -1e-8)
            if len(needed)>160:
                ordered=needed[np.argsort(values[needed])]
                needed=np.r_[ordered[:80],rng.choice(ordered[80:],80,replace=False)]
            picked[j].update(map(int,needed))

def recover(mats,pool,g,cols,ids,coords,ends,m,w,b):
    from fractions import Fraction
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'05'))
    from finite_rows import lift
    # Give every available atom a uniform positive component before rounding the common moments.
    mean=np.concatenate([mat.mean(axis=1) for mat in mats])[:,None]
    mat=hstack([g,cols,csr_matrix(mean)],format='csc')
    res=linprog(np.r_[np.zeros(mat.shape[1]-1),-1],A_eq=mat,b_eq=b,
                method='highs-ipm',options={'time_limit':100})
    print('common interior',res.success,res.x[-1] if res.success else res.message,flush=True)
    if not res.success:return
    moment=res.x[:g.shape[1]]
    for den in [10**5,10**7,10**9]:
        target=[Fraction(1)]+[Fraction(round(moment[j]*den),den) for j in ids]
        laws={}
        for end,mat,atoms in zip(ends,mats,pool):
            fit=linprog(np.zeros(len(atoms)),A_eq=csr_matrix(mat),b_eq=np.array(target,float),method='highs-ds')
            if not fit.success: break
            ix=np.flatnonzero(fit.x>1e-10)
            try: ww=lift(mat[:,ix],target)
            except ArithmeticError:break
            row=[[int(mask),int(v)] for mask,v in zip(atoms[ix],ww) if v]
            laws[end]=row
            def reflect(mask):return sum(1<<((-i)%m) for i in range(m) if mask>>i&1)
            laws[(w-1-end)%m]=[[reflect(mask),v] for mask,v in row]
        if len(laws)==m:
            out=[laws[j] for j in range(m)]
            Path(f'cycle19_free_{w}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
            print('recovered all',den,flush=True);return
    print('ordinary rounding failed',flush=True)

if __name__=='__main__':search(int(sys.argv[1]))
