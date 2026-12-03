"""Find an integer separating polynomial for prescribed moments on two coupled targets."""
from itertools import combinations
from fractions import Fraction as F
from math import gcd, lcm
from functools import reduce
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from finite_search import profile

def moment_vector(n):
    p=profile(n,0)[1:]
    return [F(1)]+p+[a*b for a,b in combinations(p,2)]

def find(s,n,M):
    b=moment_vector(n)
    masks=np.arange(1<<n)
    for t in (s,n):
        bit=lambda i:(masks>>(i-1))&1
        cnt=2*bit(t)
        for i in range(1,(t+1)//2): cnt+=2*(bit(i)&bit(t-i))
        if t%2==0: cnt+=bit(t//2)
        masks=masks[(cnt<=3)&(cnt>=int(t>=M))]
    ids=[0]+[1<<i for i in range(n)]+[(1<<i)+(1<<j) for i,j in combinations(range(n),2)]
    A=csr_matrix((np.bitwise_and.outer(masks,ids)==np.array(ids)).astype(np.int8))
    lp=linprog(np.array(b,float),A_ub=-A,b_ub=np.zeros(len(masks)),bounds=(-1,1),method='highs')
    if lp.fun>=-1e-8:return
    # Choose a low L1 polynomial of specified negative expectation.
    from scipy.sparse import hstack,vstack
    B=hstack([A,-A])
    x=linprog(np.ones(2*len(b)),A_ub=vstack([-B,np.r_[np.array(b,float),-np.array(b,float)]]),b_ub=np.r_[np.zeros(len(masks)),-1.],bounds=(0,None),method='highs').x
    raw=[F(float(v)).limit_denominator(10**5) for v in (x[:len(b)]-x[len(b):])]
    den=lcm(*(c.denominator for c in raw))
    co=[int(v*den) for v in raw]
    co=[v//reduce(gcd,co) for v in co]
    const=min((sum(v for m,v in zip(ids[1:],co[1:]) if v and m&k==m) for k in map(int,masks)),default=0)
    co[0]=-const
    exp=sum(c*v for c,v in zip(co,b))
    if exp<0:return dict(targets=[s,n],coeff={str(m):v for m,v in zip(ids,co) if v},expect=str(exp))

if __name__=='__main__':
    for n in range(2,15):
        ans=find(n-1,n,9)
        if ans:
            print(ans,flush=True)
            Path('joint_cut.json').write_text(json.dumps(ans)+'\n')
            break
