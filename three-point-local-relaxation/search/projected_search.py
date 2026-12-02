"""Find polynomial cuts on a single terminal distribution."""
import json
from itertools import combinations
from math import comb
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

def subsets(n):
    masks=np.array([0],dtype=np.int64)
    for s in range(1,n+1):
        allowed=np.ones(len(masks),bool)
        for i in range(1,(s+1)//2):
            allowed &= ((masks>>(i-1)) & (masks>>(s-i-1)) & 1)==0
        masks=np.r_[masks,masks[allowed] | 1<<(s-1)]
    return masks

def profile(m,n):
    r6=Path('../20261202-0055_et_ge5_r6/profile_8.json')
    data=json.loads(r6.read_text()) if m==8 else [[10000,[100],[41,19,11,5,24]]]
    c=[comb(2*k,k)/4**k for k in range(n+1)]
    def p(i,b):
        k=i//2
        return c[k] if i%2==0 else sum(v*c[k-j]/100 for j,v in enumerate(b) if j<=k)
    return lambda S:sum(w/10000*np.prod([p(i,b) for i in S]) for w,_,b in data)

def system(m,n,fixed):
    atoms=subsets(n)
    rows=[]; rhs=[]; names=[]; eq=[]
    def add(v,b,tag,equality=False):
        rows.append(csr_matrix(v).astype(float)); rhs.append(b);names.append(tag);eq.append(equality)
    def bit(i): return (atoms>>(i-1))&1
    rep={}
    for s in range(1,n+1):
        rep[s]=2*bit(s)+sum(2*bit(i)*bit(s-i) for i in range(1,(s+1)//2))
        if s%2==0: rep[s]+=bit(s//2)
    keep=(rep[n]<=3)&(rep[n]>=int(n>=m))
    atoms=atoms[keep]; rep={s:r[keep] for s,r in rep.items()}
    if fixed:
        mom=profile(m,n)
        for d in (1,2):
            for S in combinations(range(1,n+1),d):
                v=np.ones(len(atoms),np.int8)
                for i in S: v=v*bit(i)
                add(v,mom(S),['moment',*S],True)
    for s in range(1,n):
        t=rep[s]//2
        h=0 if s%2 else bit(s//2)
        for v in range(s+1):
            guards=[(0,1)] if not v else [(v,bit(v)),(-v,1-bit(v))]
            for label,g in guards:
                if s>=m and s%2:
                    add((t-1)*g,0,['odd',s,label],True)
                else:
                    add((1-t)*g,0,['cap',s,label])
                    if s>=m: add((t+h-1)*g,0,['cover',s,label])
    return atoms,vstack(rows,format='csr'),np.array(rhs),names,np.array(eq)

def search(m,n,fixed):
    atoms,A,b,names,eq=system(m,n,fixed)
    # Maximize separation with normalized coefficients; omitted atom inequalities priced exactly.
    lo=-1.*eq
    # row (A_j - b_j) valid with expected value >=0, seek combination negative on every atom
    pool=np.arange(0,len(atoms),max(1,len(atoms)//150))
    for it in range(100):
        # A.T y + margin <= b.y, y nonnegative for inequalities
        sub=A[:,pool].T.toarray()-b
        res=linprog(np.r_[np.zeros(len(b)),-1.], A_ub=np.c_[sub,np.ones(len(pool))],b_ub=np.zeros(len(pool)),
                    bounds=[*zip(lo,np.ones(len(b))),(0,1)],method='highs')
        if res.x[-1]<1e-7:
            print('no separation',m,n,fixed,'round',it,flush=True);return
        y=res.x[:-1]; scores=A.T@ y - b@y
        if scores.max() < -1e-7:
            for scale in [1,10,100,1000,10000,100000,1000000]:
                z=np.rint(y*scale).astype(np.int64)
                if np.max(A.T@z-b@z)<-1e-6: break
            else: raise ArithmeticError('rounding')
            cert=[[name,int(v)] for name,v in zip(names,z) if v]
            Path(f'cut_{m}_{n}_{fixed}.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
            print('cut',m,n,fixed,len(cert),'max=',np.max(A.T@z-b@z),'round',it,flush=True);return True
        bad=np.flatnonzero(scores>=-1e-8)
        rng=np.random.default_rng(it)
        pool=np.unique(np.r_[pool,np.argmax(scores),rng.choice(bad,min(150,len(bad)),replace=False)])
    print('unresolved',m,n,fixed,flush=True)
if __name__=='__main__': search(*map(int,sys.argv[1:]))
