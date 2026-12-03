"""Bounded phase-I LP for degree two, with a unit multiplier bound for discovery."""
import sys
import json
from pathlib import Path
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, block_diag, vstack, hstack, eye
from verify_phase import phase_sets


def solve(mode):
    M,N=10,20
    S={sum(1<<i for i in A) for A,_ in phase_sets(N)}
    dims=[(),*((i,) for i in range(1,N+1)),*combinations(range(1,N+1),2)]
    bits=[sum(1<<i for i in c) for c in dims]
    nums={b:i for i,b in enumerate(bits)}
    blocked=[b for b in bits if not any(mask&b==b for mask in S)]
    blocks,shares,coors,records=[],[],[],[]
    scopes=[*range(1,N+1)]+([N] if mode=='anchor' else [])
    for step,n in enumerate(scopes):
        anchor=(step==N)
        if mode=='all' or anchor or (n==N and mode=='end'):
            masks=np.array(sorted({m&((1<<(n+1))-1) for m in S}))
        else:
            masks=np.arange(1,1<<(n+1),2)
            for b in blocked:
                if b<1<<(n+1):
                    masks=masks[masks&b!=b]
        r=sum(((masks>>i)&1)*((masks>>(n-i))&1) for i in range(n+1))
        if not anchor:
            masks=masks[(r<=3)&((n<M)|(r>0))]
        coords=[b for b in bits if b<(1<<(n+1)) and b not in blocked]
        # Use integer features and a shared column per nonconstant monomial.
        D=np.array([((masks&b)==b).astype(np.int8) for b in coords])
        H=np.zeros((len(coords),len(bits)-1),dtype=np.int8)
        for j,b in enumerate(coords[1:],1):
            H[j,nums[b]-1]=-1
        blocks.append(csc_matrix(D));shares.append(csc_matrix(H))
        coors.append(coords);records.append(masks)
    A=hstack([vstack(shares),block_diag(blocks)],format='csc')
    b=np.concatenate([np.r_[1,np.zeros(len(v)-1,dtype=int)] for v in coors])
    # Phase slacks only on normalization; always feasible by taking all real weights zero.
    norms=np.flatnonzero(b)
    mat=hstack([A,eye(len(b),format='csc')[:,norms]],format='csc')
    res=linprog(np.r_[np.zeros(A.shape[1]),np.ones(len(scopes))],A_eq=mat,b_eq=b,
                bounds=[(0,None)]*mat.shape[1],method='highs-ds',options={'time_limit':40})
    print(mode,mat.shape,res.status,res.fun,flush=True)
    if not res.success:return
    if res.fun<1e-8:
        off=len(bits)-1
        rows={n:[[int(x),float(w)] for x,w in zip(v,res.x[k:k+len(v)]) if w>1e-10]
              for n,v,k in zip(range(1,len(scopes)+1),records,np.cumsum([off,*map(len,records[:-1])]))}
        Path('phase_primal_support.json').write_text(json.dumps(rows))
        return
    prices=-res.eqlin.marginals
    for scale in (1,10,100,1000,100000):
        rows=[];off=0
        for v in coors:
            rows.append(dict(zip(v[1:],map(int,np.rint(scale*prices[off+1:off+len(v)])))))
            off+=len(v)
        for mon in bits[1:]:
            a=sum(row.get(mon,0) for row in rows)
            if a:rows[-1][mon]=rows[-1].get(mon,0)-a
        for row,masks in zip(rows,records):
            row[0]=-int(sum((w*((masks&c)==c) for c,w in row.items() if w),np.zeros(len(masks),dtype=int)).min())
        if sum(row[0] for row in rows)<0:
            obj={'mode':mode,'rows':{n:[[k,x] for k,x in row.items() if x] for n,row in enumerate(rows,1)}}
            Path('phase_pairs_'+mode+'.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
            print('constant',sum(row[0] for row in rows));return

if __name__=='__main__': solve(sys.argv[1])
