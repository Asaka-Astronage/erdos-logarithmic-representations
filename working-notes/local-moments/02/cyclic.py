"""Reduce the cyclic marginal LP using multiplication by units fixing the coverage set."""
import itertools
import json
import sys
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix,hstack,eye

def run(m,K,holes,skip_zero=False):
    domain=set(range(m)) - ({0} if skip_zero else set()); required=domain-set(holes)
    units=[u for u in range(1,m) if gcd(u,m)==1 and {u*a%m for a in required}==required]
    targets=sorted({min(n*u%m for u in units) for n in domain})
    coords=[(i,) for i in range(1,m)]+list(itertools.combinations(range(1,m),2))
    def orbit(c): return min(tuple(sorted(u*i%m for i in c)) for u in units)
    classes=sorted({orbit(c) for c in coords})
    masks=np.arange(1<<(m-1))
    x=[np.ones(len(masks),dtype=int)]+[(masks>>(i-1))&1 for i in range(1,m)]
    feature=np.vstack([np.ones(len(masks),dtype=int)]+[np.prod([x[i] for i in c],axis=0) for c in coords])
    # One law per target orbit. Its global variables are invariant by averaging.
    from scipy.sparse import block_diag, vstack
    blocks=[]; records=[]; rhs=[]
    for n in targets:
        r=sum(x[i]*x[(n-i)%m] for i in range(m))
        idx=np.flatnonzero((r<=K)&((r>=1)|(n not in required)))
        records.append((n,idx)); blocks.append(csc_matrix(feature[:,idx])); rhs.extend([1]+[0]*len(coords))
    small=np.zeros((len(coords)+1,len(classes)))
    for i,c in enumerate(coords): small[i+1,classes.index(orbit(c))]=-1
    mat=hstack([vstack([csc_matrix(small)]*len(blocks)),block_diag(blocks)],format='csc')
    norm=np.arange(0,len(rhs),len(coords)+1)
    mat=hstack([mat,eye(len(rhs),format='csc')[:,norm]],format='csc')
    cost=np.r_[np.zeros(mat.shape[1]-len(norm)),np.ones(len(norm))]
    res=linprog(cost,A_eq=mat,b_eq=rhs,bounds=[(None,None)]*len(classes)+[(0,None)]*(len(cost)-len(classes)),method='highs-ds')
    assert res.success
    print(m,K,holes,'orbits',targets,'objective',res.fun,flush=True)
    info=dict(m=m,K=K,holes=holes,units=units,skip_zero=skip_zero)
    if res.fun>1e-6:
        p=-res.eqlin.marginals.reshape(len(targets),-1)
        for scale in (1,2,6,24,120,1000,10**5,10**8):
            v=np.rint(p[:,1:]*scale).astype(np.int64)
            for c in classes:
                cols=[j for j,t in enumerate(coords) if orbit(t)==c]
                v[0,cols[0]]-=v[:,cols].sum()
            constants=[-int((row@feature[1:,ix]).min()) for row,(_,ix) in zip(v,records)]
            if sum(constants)<0:
                info['dual']={n:[[[],b]]+[[list(c),int(w)] for c,w in zip(coords,row) if w] for (n,_),b,row in zip(records,constants,v)}
                break
        assert 'dual' in info
    else:
        from exact_laws import basic_solution
        pos=np.flatnonzero(abs(res.x[:len(cost)-len(norm)])>1e-10)
        weights=basic_solution(mat[:,pos].toarray().astype(int),np.array(rhs))
        assert min(weights)>=0
        lookup=dict(zip(pos,weights)); off=len(classes); laws={}
        for n,ix in records:
            weights=[(int(mask),lookup[off+k]) for k,mask in enumerate(ix) if off+k in lookup]; off+=len(ix)
            den=lcm(*(v.denominator for _,v in weights))
            laws[n]=[[mask,int(v*den)] for mask,v in weights]
        info['laws']=laws
    Path('cyclic_'+str(m)+'_'+str(K)+'_'+('-'.join(map(str,holes)) or 'all')+('_skip0' if skip_zero else '')+'.json').write_text(json.dumps(info,separators=(',',':'))+'\n')

if __name__=='__main__': run(int(sys.argv[1]),int(sys.argv[2]),[int(v) for v in sys.argv[3:] if v!='--skip0'],'--skip0' in sys.argv)
