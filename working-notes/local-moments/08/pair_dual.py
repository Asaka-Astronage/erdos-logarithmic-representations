"""Restricted columns and full integer pricing for two targets in one row."""
import json
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import block_diag,csc_matrix,hstack,vstack,eye

def solve(k,m,n,gaps):
    coords=[0]+[1<<i for i in range(n)]+[(1<<i)|(1<<j) for i,j in combinations(range(n),2)]
    all_masks=np.arange(1<<n)
    valid=[]
    for s in range(1,n+1):
        r=2*(all_masks>>(s-1)&1)
        for i in range(1,s//2+1):
            r+=(2-int(2*i==s))*(all_masks>>(i-1)&1)*(all_masks>>(s-i-1)&1)
        valid.append((r<=k)&((r>0)|(s<m)))
    bad=sum((~v).astype(np.int16) for v in valid)
    rows=[(s,t) for t in range(2,n+1) for s in range(1,t) if t-s in gaps and s>=2]
    blocks=[]
    common=[]
    chosen=[]
    mon=[]
    offsets=[]
    offset=0
    for s,t in rows:
        a=all_masks[:1<<t]
        atoms=a[(valid[s-1]&valid[t-1])[:len(a)]]
        ids=np.flatnonzero(np.array(coords)<1<<t)
        codes=np.array(coords)[ids]
        F=((atoms[None,:]&codes[:,None])==codes[:,None]).astype(np.int8)
        blocks.append(F)
        mon.append(codes)
        chosen.append(set(np.flatnonzero(bad[atoms]<=1).tolist()) or {0})
        g=np.zeros((len(ids),len(coords)-1),dtype=np.int8)
        for j,idx in enumerate(ids[1:],1):g[j,idx-1]=-1
        common.append(csc_matrix(g));offsets.append(offset);offset+=len(ids)
    A=vstack(common,format='csc')
    slack=eye(offset,format='csc')
    b=np.zeros(offset);b[offsets]=1
    for epoch in range(90):
        ix=[sorted(c) for c in chosen]
        mat=hstack([A,block_diag([csc_matrix(F[:,j]) for F,j in zip(blocks,ix)]),slack,-slack],format='csc')
        cost=np.zeros(mat.shape[1]);cost[-2*offset:]=1
        lp=linprog(cost,A_eq=mat,b_eq=b,bounds=[(None,None)]*(len(coords)-1)+[(0,None)]*(len(cost)-len(coords)+1),
                   method='highs-ds',options={'time_limit':75})
        if not lp.success:
            print(lp.message);return
        print(epoch,len(rows),sum(map(len,ix)),lp.fun,flush=True)
        if lp.fun<1e-9:
            return
        dual=-lp.eqlin.marginals
        for scale in (10**5,):
            terms=[]
            for i,codes in enumerate(mon):
                vals=np.rint(dual[offsets[i]:offsets[i]+len(codes)]*scale).astype(np.int64)
                terms.append(dict(zip(map(int,codes),map(int,vals))))
            for code in coords[1:]:
                used=[f for f in terms if code in f]
                if used:used[-1][code]-=sum(f[code] for f in used)
            for i,(F,codes,term) in enumerate(zip(blocks,mon,terms)):
                val=np.array([term[int(c)] for c in codes[1:]])@F[1:]
                term[0]=-int(val.min())
                err=val+dual[offsets[i]]*scale
                violating=np.flatnonzero(err<-5)
                if len(violating)>24:
                    order=violating[np.argsort(err[violating],kind='stable')]
                    violating=np.r_[order[:12],order[np.linspace(12,len(order)-1,12,dtype=int)]]
                chosen[i].update(map(int,violating))
            const=sum(f[0] for f in terms)
            if const<0:
                ans=[dict(targets=row,terms=[[c,v] for c,v in f.items() if v]) for row,f in zip(rows,terms) if any(f.values())]
                Path('pair_cut.json').write_text(json.dumps(dict(K=k,M=m,N=n,rows=ans))+'\n')
                print('exact separation',const,len(ans),flush=True)
                return

if __name__=='__main__':
    k,m,n,*gaps=map(int,sys.argv[1:])
    solve(k,m,n,gaps)
