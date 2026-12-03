"""Search for rational one-point laws, initially keeping the phase in every row."""
from math import lcm
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, block_diag, vstack, hstack
from cycle_search import basic_solution
from verify_phase import phase_sets


def solve():
    M,N=10,20
    all_masks={sum(1<<i for i in A) for A,_ in phase_sets(N)}
    shares,blocks,records=[],[],[]
    for n in range(1,N+1):
        masks=np.array(sorted({x & ((1<<(n+1))-1) for x in all_masks}))
        r=sum(((masks>>i)&1)*((masks>>(n-i))&1) for i in range(n+1))
        masks=masks[(r<=3)&((n<M)|(r>0))]
        D=np.array([(masks>>i)&1 for i in range(n+1)])
        H=np.zeros((n+1,N),dtype=int)
        H[1:,:n]=-np.eye(n,dtype=int)
        shares.append(csc_matrix(H));blocks.append(csc_matrix(D));records.append(masks)
    A=hstack([vstack(shares),block_diag(blocks)],format='csc')
    b=np.concatenate([np.r_[1,np.zeros(n,dtype=int)] for n in range(1,N+1)])
    res=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=b,method='highs-ds')
    print(res.message)
    if not res.success:return
    supp=np.flatnonzero(res.x>1e-9)
    v=basic_solution(A[:,supp].toarray().astype(int),b);ws=dict(zip(supp,v))
    off=N
    rows={}
    for n,masks in enumerate(records,1):
        pairs=[(int(x),ws[i+off]) for i,x in enumerate(masks) if i+off in ws]
        den=lcm(*(w.denominator for _,w in pairs))
        rows[n]=[[mask,int(w*den)] for mask,w in pairs]
        off+=len(masks)
    Path('phase_one.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')

if __name__=='__main__':
    solve()
