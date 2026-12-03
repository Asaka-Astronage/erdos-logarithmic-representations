"""Cutting-plane search over odd numerator coefficients with the even numerator fixed."""
import sys
from functools import lru_cache
from itertools import combinations
import numpy as np
from scipy.optimize import linprog,minimize
from scipy.sparse import csr_matrix
from explore import profile, family

@lru_cache(None)
def matrix(n,M):
    coords=[0]+[1<<i for i in range(n)]+[(1<<i)+(1<<j) for i,j in combinations(range(n),2)]
    masks=np.arange(1<<n)
    bit=lambda i:(masks>>(i-1))&1
    cnt=2*bit(n)
    for i in range(1,(n+1)//2): cnt+=2*(bit(i)&bit(n-i))
    if n%2==0: cnt+=bit(n//2)
    masks=masks[(cnt<=3)&(cnt>=int(n>=M))]
    A=(np.bitwise_and.outer(coords,masks)==np.array(coords)[:,None]).astype(float)
    return csr_matrix(A.T)

def tune(d,M,stop):
    c=profile([1],[1],2*stop)
    v=np.zeros((stop+1,d+1))
    for i in range(stop+1):
        if i%2==0: v[i]=c[i]
        else:
            for j in range(min(d,i//2)+1): v[i,j]=c[i-2*j]
    # x is full odd numerator, sum=1
    def moments(n):
        w=v[1:n+1]
        lhs=[np.outer(np.ones(d+1),np.ones(d+1))]
        lhs.extend(np.outer(row,np.ones(d+1)) for row in w)
        lhs.extend(np.outer(row,other) for row,other in combinations(w,2))
        return np.array(lhs)
    polys=[None]+[moments(n) for n in range(1,stop+1)]
    rng=np.random.default_rng(103)
    x=np.array(family(d)[1])
    cuts=[]
    for step in range(100):
        worst=0
        for n in range(1,stop+1):
            b=(polys[n]@x)@x
            lp=linprog(b,A_ub=-matrix(n,M),b_ub=np.zeros(matrix(n,M).shape[0]),bounds=(-1,1),method='highs')
            if lp.fun < -1e-7:
                A=lp.x@polys[n].reshape(len(b),-1);cuts.append(A.reshape(d+1,d+1))
                worst=min(worst,lp.fun)
        print(step, np.round(x,7),worst,flush=True)
        if not worst: return
        H=np.array(cuts)
        cons=[dict(type='eq',fun=lambda s:s[:-1].sum()-1),
              dict(type='ineq',fun=lambda s:((H@s[:-1])@s[:-1])-s[-1])]
        guesses=[x, rng.dirichlet(np.ones(d+1))]
        opts=[minimize(lambda s:-s[-1],np.r_[g,-1],constraints=cons,bounds=[(-.5,1)]*(d+1)+[(-1,.01)],method='SLSQP',options={'ftol':1e-11}) for g in guesses]
        opt=min(opts,key=lambda sol:sol.fun)
        if abs(opt.x[-1]-worst)<1e-8: return
        x=opt.x[:-1]
if __name__=='__main__': tune(*map(int,sys.argv[1:]))
