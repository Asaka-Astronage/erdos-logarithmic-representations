"""Search convex combinations of rational tail profiles with independent pair moments in each component."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import json,sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def library(d,seed=131):
    rng=np.random.default_rng(seed)
    raw=rng.integers(-30,66,(18000,d))
    raw=np.column_stack((raw,100-raw.sum(axis=1)))
    raw=np.vstack((raw,[41,19,11,5,24])) if d==4 else raw
    c=np.array([comb(2*j,j)/4**j for j in range(51)])
    z=np.stack([np.r_[np.zeros(j),c[:51-j]] for j in range(d+1)])
    odd=raw@z/100
    good=(odd.min(axis=1)>=0)&(odd.max(axis=1)<=0.54)&(abs(raw).sum(axis=1)<=190)
    raw=np.unique(raw[good],axis=0)
    p=np.empty((len(raw),101))
    p[:,::2]=c
    p[:,1::2]=raw@z[:,:50]/100
    return raw,p

def find(m,d,stop):
    raw,p=library(d)
    nums=len(raw)
    mats=[]; row_data=[]
    rng=np.random.default_rng(309)
    for n in range(1,stop+1):
        pairs=list(combinations(range(1,n+1),2))
        codes=np.array([0]+[1<<(i-1) for i in range(1,n+1)]+[(1<<(i-1))|(1<<(j-1)) for i,j in pairs])
        if n<=14: masks=np.arange(1<<n)
        else: masks=np.unique((rng.random((32000,n))<.35)@(1<<np.arange(n)))
        count=2*(masks>>(n-1)&1)
        for i in range(1,(n+1)//2): count+=2*(masks>>(i-1)&masks>>(n-i-1)&1)
        if not n%2: count+=masks>>(n//2-1)&1
        masks=masks[(count<=3)&(count>=int(n>=m))]
        mat=csr_matrix((masks[:,None]&codes)==codes,dtype=np.int8)
        mats.append(mat)
        row_data.append(np.column_stack((np.ones(nums),p[:,1:n+1],*[p[:,i]*p[:,j] for i,j in pairs])))
    # Find a single mixture compatible with all local hulls.
    cuts=[]; mix=np.zeros(nums); mix[np.argmin(np.max(p[:,1:15],axis=1))]=1
    cost=np.max(p[:,1:20],axis=1)+.003*rng.random(nums)
    for step in range(90):
        worst=0
        for n,(mat,b) in enumerate(zip(mats,row_data),1):
            rhs=mix@b
            sol=linprog(rhs,A_ub=-mat,b_ub=np.zeros(mat.shape[0]),bounds=(-1,1),method='highs')
            if sol.fun< -1e-7:
                cuts.append(b@sol.x); worst=min(worst,sol.fun)
        print(step,nums,len(cuts),round(worst,6),flush=True)
        if not worst:
            support=np.flatnonzero(mix>1e-9)
            out=[[raw[j].tolist(),str(F(float(mix[j])).limit_denominator(10**10))] for j in support]
            Path(f'mixture_{m}_{d}.json').write_text(json.dumps(out)+'\n')
            print(out,flush=True)
            return
        res=linprog(cost,A_ub=-np.array(cuts),b_ub=np.full(len(cuts),-0.00008),A_eq=np.ones((1,nums)),b_eq=[1],method='highs')
        if not res.success:
            print('library exhausted',res.message,flush=True)
            return
        mix=res.x
if __name__=='__main__':find(*map(int,sys.argv[1:]))
