"""Restricted-column phase I with exact integer repricing of each target."""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import eye,hstack,vstack,block_diag,csc_matrix
from fractions import Fraction
from math import lcm
from exact_laws import normalize
from cores import allowed,coords,write

def run(K,M,N):
    C=coords(N)
    rows=[]; masks=[]; keys=[]; picked=[]; glob=[]; b=[]; norm=[]
    offset=0
    for n in range(1,N+1):
        m=allowed(K,M,n); masks.append(m)
        cs=[c for c in C if c[-1]<=n and c[-1]<N]
        keys.append(cs)
        f=np.ones((1+len(cs),len(m)),dtype=np.int8)
        g=np.zeros((len(f),len(C)),dtype=np.int8)
        for j,c in enumerate(cs,1):
            code=sum(1<<(i-1) for i in c); f[j]=((m&code)==code);g[j,C.index(c)]=-1
        # Start with all viable prefixes and their one-target errors.
        bad=np.zeros(len(m),dtype=int)
        for i in range(1,n):
            r=2*((m>>(i-1))&1)
            for h in range(1,i//2+1):
                r+=(1 if h*2==i else 2)*((m>>(h-1))&1)*((m>>(i-h-1))&1)
            bad+=((r>K)|((r==0)&(i>=M)))
        picked.append(set(np.flatnonzero(bad<=1).tolist()) or {0})
        rows.append(f);glob.append(csc_matrix(g))
        norm.append(offset); b.extend([1]+[0]*len(cs)); offset+=len(f)
    globals_=vstack(glob)
    slacks=eye(len(b),format='csc')[:,norm]
    for it in range(150):
        indices=[sorted(s) for s in picked]
        mat=hstack([globals_,block_diag([csc_matrix(f[:,ix]) for f,ix in zip(rows,indices)]),slacks],format='csc')
        cost=np.zeros(mat.shape[1]);cost[-N:]=1
        opt=linprog(cost,A_eq=mat,b_eq=b,bounds=[(None,None)]*len(C)+[(0,None)]*(len(cost)-len(C)),method='highs-ipm')
        assert opt.success,opt.message
        print(it,sum(map(len,picked)),opt.fun,flush=True)
        if opt.fun<1e-9:
            off=len(C);laws={}
            for n,ix in enumerate(indices,1):
                vals=opt.x[off:off+len(ix)];off+=len(ix)
                weights=[(int(masks[n-1][ix[j]]),Fraction(float(vals[j])).limit_denominator(10**7)) for j in np.flatnonzero(vals>1e-10)]
                den=lcm(*(v.denominator for _,v in weights))
                laws[str(n)]=[[mask,int(v*den)] for mask,v in weights]
            write(f'priced_{K}_{M}_{N}.json',dict(K=K,M=M,N=N,laws=normalize(laws,C)))
            return
        p=-opt.eqlin.marginals
        q={}
        for n,(j,cs) in enumerate(zip(norm,keys),1):
            q[n]={c:int(round(p[j+k]*10**6)) for k,c in enumerate(cs,1)}
        for c in C:
            ns=[n for n,row in q.items() if c in row]
            if ns:q[ns[-1]][c]-=sum(q[n][c] for n in ns)
        for n,(f,j,ix,cs) in enumerate(zip(rows,norm,indices,keys),1):
            co=np.array([q[n][c] for c in cs],dtype=np.int64)
            val=co@f[1:]
            q[n][()]=-int(val.min())
            slack=val+p[j]*10**6
            missing=np.flatnonzero(slack< -10)
            # Cap the per-scope batch while including varied violating configurations.
            if len(missing)>60:
                ordered=missing[np.argsort(slack[missing],kind='stable')]
                missing=np.r_[ordered[:30],ordered[np.linspace(30,len(ordered)-1,30,dtype=int)]]
            picked[n-1].update(missing.tolist())
        if sum(row[()] for row in q.values())<0:
            dual={n:[[list(c),v] for c,v in row.items() if v] for n,row in q.items()}
            write(f'priced_{K}_{M}_{N}.json',dict(K=K,M=M,N=N,dual=dual))
            return
    raise RuntimeError('iteration budget')

if __name__=='__main__':run(*map(int,sys.argv[1:]))
