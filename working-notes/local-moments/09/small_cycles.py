"""Free cyclic moments with one representative distribution per unit orbit."""
import itertools
import json
import sys
from math import gcd, lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import block_diag, csc_matrix, hstack, vstack, eye
from cycle_search import basic_solution


def solve(m):
    units = [g for g in range(1,m) if gcd(g,m)==1]
    reps = sorted({min(g*s%m for g in units) for s in range(m)})
    bad = {tuple(sorted((a,b))) for a in range(1,m) for b in ((-a)%m,(2*a)%m) if b and a!=b}
    def orbit(c):
        return min(tuple(sorted(g*a % m for a in c)) for g in units)
    coords = [(i,) for i in range(1,m)] + [p for p in itertools.combinations(range(1,m),2) if p not in bad]
    orbits = sorted({orbit(c) for c in coords})
    index = [orbits.index(orbit(c)) for c in coords]
    masks = [1]
    for i in range(1,m):
        conflict = sum(1<<a for a in range(1,i) if (a,i) in bad)
        masks += [x | (1<<i) for x in masks if not x & conflict]
    masks = np.array(masks)
    coord_bits = [sum(1<<i for i in c) for c in coords]
    feats = np.array([np.ones(len(masks), dtype=np.int8)]+[((masks & b)==b).astype(np.int8) for b in coord_bits])
    ids,blocks=[],[]
    for s in reps:
        rs=sum(((masks>>a)&1)*((masks>>((s-a)%m))&1) for a in range(m))
        cols=np.flatnonzero((1<=rs)&(rs<=2))
        ids.append(cols)
        blocks.append(csc_matrix(feats[:,cols]))
    D=len(coords)+1
    share=np.zeros((D,len(orbits)),dtype=int)
    share[np.arange(1,D),index]=-1
    A=hstack([vstack([csc_matrix(share)]*len(reps)),block_diag(blocks)],format='csc')
    b=np.tile(np.r_[1,np.zeros(D-1,dtype=int)],len(reps))
    phase=hstack([A,eye(len(b),format='csc')[:,np.arange(0,len(b),D)]],format='csc')
    res=linprog(np.r_[np.zeros(A.shape[1]),np.ones(len(reps))],A_eq=phase,b_eq=b,
                bounds=[(None,None)]*len(orbits)+[(0,None)]*(phase.shape[1]-len(orbits)),method='highs-ds')
    assert res.success
    data=dict(m=m)
    if res.fun < 1e-8:
        pos=np.flatnonzero(abs(res.x[:A.shape[1]])>1e-9)
        wt=basic_solution(A[:,pos].toarray().astype(int),b)
        ws=dict(zip(pos,wt))
        off=len(orbits)
        data['laws']={}
        for s,cols in zip(reps,ids):
            pairs=[(int(masks[c]),ws[off+i]) for i,c in enumerate(cols) if off+i in ws]
            den=lcm(*(v.denominator for _,v in pairs))
            data['laws'][s]=[[mask,int(v*den)] for mask,v in pairs]
            off+=len(cols)
    else:
        price=-res.eqlin.marginals.reshape(len(reps),D)[:,1:]
        for scale in (1,10,100,1000,10**5):
            v=np.rint(price*scale).astype(int)
            for j in range(len(orbits)):
                cols=[i for i,t in enumerate(index) if t==j]
                v[0,cols[0]]-=v[:,cols].sum()
            cs=[-int((row @ feats[1:,c]).min()) for row,c in zip(v,ids)]
            if sum(cs)<0:
                data['rows']={s:[[0,n]]+[[bit,int(a)] for bit,a in zip(coord_bits,row) if a] for s,n,row in zip(reps,cs,v)}
                break
        assert 'rows' in data
    print(m,'free',res.fun,'orbits',reps,'legal supports',len(masks),flush=True)
    Path(f'small_{m}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')

if __name__=='__main__':
    for arg in sys.argv[1:]:
        solve(int(arg))
