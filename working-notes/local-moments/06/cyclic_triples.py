"""Find two prototype rows for a prime cyclic group with shared cubic moments."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'05'))
from finite_rows import lift

def search(m):
    atoms=2*np.arange(1<<(m-1))+1
    for i,j in combinations(range(1,m),2):
        s=(i+j)%m
        if s:
            code=(1<<i)|(1<<j)|(1<<s)
            atoms=atoms[atoms&code!=code]
    def allowed(s):
        r=sum(atoms>>i & atoms>>((s-i)%m) & 1 for i in range(m))
        return atoms[(r>0)&(r<=3)]
    def orbit(a):
        sites=[i for i in range(m) if a>>i&1]
        return [sum(1<<((t*i)%m) for i in sites) for t in range(1,m)]
    representatives=[]
    covered=set()
    for a in allowed(0):
        if int(a) not in covered:
            o=orbit(int(a))
            covered.update(o)
            representatives.append(o)
    one=allowed(1)
    codes=[sum(1<<i for i in c) for d in (1,2,3) for c in combinations(range(1,m),d)]
    # Row zero is invariant under multiplication by every nonzero residue.
    codes=np.array(codes)[:,None]
    zero=np.array([np.count_nonzero((np.array(o)&codes)==codes,axis=1) for o in representatives]).T
    first=((one&codes)==codes)*(m-1)
    a=np.block([[np.ones((1,zero.shape[1]),int),np.zeros((1,len(one)),int)],
                [np.zeros((1,zero.shape[1]),int),np.ones((1,len(one)),int)],
                [-zero,first]])
    rhs=[1,1]+[0]*len(codes)
    lp=linprog(np.zeros(a.shape[1]),A_eq=csr_matrix(a),b_eq=rhs,method='highs-ds')
    print(m,lp.message,flush=True)
    if not lp.success:
        # Separate the first target hull from invariant moments of target zero.
        block=np.vstack((np.column_stack((np.ones(len(one),int),first.T//(m-1))),
                         -np.column_stack((np.full(zero.shape[1],m-1),zero.T))))
        b=np.r_[np.zeros(len(one)),np.full(zero.shape[1],m-1)]
        mat=csr_matrix(block)
        res=linprog(np.ones(2*block.shape[1]),A_ub=hstack((-mat,mat)),b_ub=-b,method='highs')
        assert res.success
        f=res.x[:block.shape[1]]-res.x[block.shape[1]:]
        for scale in (1,2,3,6,12,24,120,1000,100000):
            coeff=np.rint(scale*f).astype(np.int64)
            coeff[0]-=min(block[:len(one)]@coeff)
            margin=min(block[len(one):]@coeff)
            if margin>0: break
        else: raise ArithmeticError('rounding error')
        terms=[[int(c),int(v)] for c,v in zip([0,*codes[:,0]],coeff) if v]
        out=dict(modulus=m,terms=terms,margin=int(margin))
        Path(f'cycle_cubic_cut_{m}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
        print('integer separation',len(terms),margin,flush=True)
        return
    ix=np.flatnonzero(lp.x>1e-11)
    # Solve on the selected support, then recover every cyclic row as actual atoms.
    weights=lift(a[:,ix],list(map(Fraction,rhs)))
    from collections import Counter
    from math import gcd
    laws=[Counter() for _ in range(m)]
    for j,weight in zip(ix,weights):
        weight=int(weight)
        if j<len(representatives):
            for v in representatives[j]: laws[0][v]+=weight
        else:
            for n,v in enumerate(orbit(int(one[j-len(representatives)])),1):
                laws[n][v]+=weight
    out=[]
    for row in laws:
        div=gcd(*row.values())
        out.append([[int(k),v//div] for k,v in row.items() if v])
    path=Path(f'cyclic_triples_{m}.json')
    path.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(path,sum(map(len,out)),flush=True)
if __name__=='__main__': search(int(sys.argv[1]))
